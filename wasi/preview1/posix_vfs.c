// Audited Sandboxed POSIX `*at` VFS Shim for WASI Preview 1 (macOS & Linux).
// Enforces strict capability containment inside preopened directory FDs using component-by-component
// `fstatat(..., AT_SYMLINK_NOFOLLOW)` + `readlinkat` + `openat(..., O_NOFOLLOW)` traversal.
// Zero ambient path access: `..` escaping the preopen root or absolute symlinks fail with ERRNO_NOTCAPABLE.

#define _DARWIN_C_SOURCE 1
#define _GNU_SOURCE 1

#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <dirent.h>
#include <unistd.h>

// WASI Preview 1 errno constants (`wasi_snapshot_preview1.witx`)
#define WASI_ESUCCESS    0
#define WASI_EACCES      2
#define WASI_EBADF       8
#define WASI_EEXIST      20
#define WASI_EINVAL      28
#define WASI_EIO         29
#define WASI_EISDIR      31
#define WASI_ELOOP       32
#define WASI_ENAMETOOLONG 37
#define WASI_ENOENT      44
#define WASI_ENOSYS      52
#define WASI_ENOTDIR     54
#define WASI_ENOTEMPTY   55
#define WASI_ENOTSOCK    57
#define WASI_EPERM       63
#define WASI_EROFS       69
#define WASI_ESPIPE      70
#define WASI_EXDEV       75
#define WASI_ENOTCAPABLE 76

#define WASI_FT_UNKNOWN  0
#define WASI_FT_CHARDEV  2
#define WASI_FT_DIR      3
#define WASI_FT_REGFILE  4
#define WASI_FT_SYMLINK  7

#define WASI_O_CREAT     1
#define WASI_O_DIRECTORY 2
#define WASI_O_EXCL      4
#define WASI_O_TRUNC     8

#define WASI_FDFLAG_APPEND   1
#define WASI_FDFLAG_NONBLOCK 4

#define WASI_FSTFLAGS_ATIM     1
#define WASI_FSTFLAGS_ATIM_NOW 2
#define WASI_FSTFLAGS_MTIM     4
#define WASI_FSTFLAGS_MTIM_NOW 8

static int posix_to_wasi_errno(int e) {
    switch (e) {
        case 0: return WASI_ESUCCESS;
        case EACCES: return WASI_EACCES;
        case EBADF: return WASI_EBADF;
        case EEXIST: return WASI_EEXIST;
        case EINVAL: return WASI_EINVAL;
        case EIO: return WASI_EIO;
        case EISDIR: return WASI_EISDIR;
        case ELOOP: return WASI_ELOOP;
        case ENAMETOOLONG: return WASI_ENAMETOOLONG;
        case ENOENT: return WASI_ENOENT;
        case ENOSYS: return WASI_ENOSYS;
        case ENOTDIR: return WASI_ENOTDIR;
        case ENOTEMPTY: return WASI_ENOTEMPTY;
        case ENOTSOCK: return WASI_ENOTSOCK;
        case EPERM: return WASI_EPERM;
        case EROFS: return WASI_EROFS;
        case ESPIPE: return WASI_ESPIPE;
        case EXDEV: return WASI_EXDEV;
        default: return WASI_EIO;
    }
}

static uint8_t mode_to_wasi_ft(mode_t m) {
    if (S_ISDIR(m)) return WASI_FT_DIR;
    if (S_ISREG(m)) return WASI_FT_REGFILE;
    if (S_ISLNK(m)) return WASI_FT_SYMLINK;
    if (S_ISCHR(m)) return WASI_FT_CHARDEV;
    return WASI_FT_UNKNOWN;
}

static uint64_t timespec_to_ns(struct timespec ts) {
    if (ts.tv_sec < 0) return 0;
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void fill_wasi_filestat64(const struct stat *st, uint8_t *out64) {
    memset(out64, 0, 64);
    uint64_t dev = (uint64_t)st->st_dev;
    uint64_t ino = (uint64_t)st->st_ino;
    uint8_t ft = mode_to_wasi_ft(st->st_mode);
    uint64_t nlink = (uint64_t)st->st_nlink;
    uint64_t sz = S_ISDIR(st->st_mode) ? 0ULL : (uint64_t)st->st_size;
#if defined(__APPLE__)
    uint64_t atim = timespec_to_ns(st->st_atimespec);
    uint64_t mtim = timespec_to_ns(st->st_mtimespec);
    uint64_t ctim = timespec_to_ns(st->st_ctimespec);
#else
    uint64_t atim = timespec_to_ns(st->st_atim);
    uint64_t mtim = timespec_to_ns(st->st_mtim);
    uint64_t ctim = timespec_to_ns(st->st_ctim);
#endif
    memcpy(out64 + 0,  &dev, 8);
    memcpy(out64 + 8,  &ino, 8);
    out64[16] = ft;
    memcpy(out64 + 24, &nlink, 8);
    memcpy(out64 + 32, &sz, 8);
    memcpy(out64 + 40, &atim, 8);
    memcpy(out64 + 48, &mtim, 8);
    memcpy(out64 + 56, &ctim, 8);
}

static char *copy_cstr(const uint8_t *p, int64_t n) {
    if (n < 0) return NULL;
    char *s = (char *)malloc((size_t)n + 1);
    if (!s) return NULL;
    if (n > 0) memcpy(s, p, (size_t)n);
    s[n] = '\0';
    return s;
}

static int has_embedded_nul(const uint8_t *p, int64_t n) {
    for (int64_t i = 0; i < n; i++) {
        if (p[i] == 0) return 1;
    }
    return 0;
}

// Sandboxed path resolver: walks `rel` relative to `base_dirfd` without ever escaping above it.
// Produces an owned `parent_fd` (caller MUST close if `*out_parent_owned != 0`), leaf name
// `out_leaf` (or "." if path refers to the directory itself), and `*out_trailing_slash`.
#define MAX_COMP_STACK 128
#define MAX_SYM_HOPS   40
#define MAX_PATH_WORK  8192

static int resolve_sandboxed(
    int base_dirfd,
    const uint8_t *rel_bytes,
    int64_t rel_len,
    int follow_final,
    int *out_parent_fd,
    int *out_parent_owned,
    char *out_leaf,
    size_t out_leaf_cap,
    int *out_trailing_slash
) {
    if (rel_len <= 0) return WASI_ENOENT;
    if (has_embedded_nul(rel_bytes, rel_len)) return WASI_EINVAL;
    if (rel_bytes[0] == '/') return WASI_ENOTCAPABLE;
    if (rel_len >= MAX_PATH_WORK) return WASI_ENAMETOOLONG;

    char work[MAX_PATH_WORK];
    memcpy(work, rel_bytes, (size_t)rel_len);
    work[rel_len] = '\0';

    int dir_stack[MAX_COMP_STACK];
    int stack_len = 0;
    dir_stack[stack_len++] = base_dirfd; // index 0 is borrowed, indices >= 1 are owned

    int sym_hops = 0;
    int trailing_slash = (rel_bytes[rel_len - 1] == '/') ? 1 : 0;

    char *pos = work;
    char leaf[1024];
    leaf[0] = '.';
    leaf[1] = '\0';
    int has_leaf = 0;

    while (1) {
        while (*pos == '/') pos++;
        if (*pos == '\0') {
            break;
        }
        char *start = pos;
        while (*pos != '\0' && *pos != '/') pos++;
        size_t clen = (size_t)(pos - start);
        char *rest = pos;
        while (*rest == '/') rest++;
        int is_last = (*rest == '\0') ? 1 : 0;
        int had_slash_after = (*pos == '/') ? 1 : 0;

        if (clen >= sizeof(leaf)) {
            for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
            return WASI_ENAMETOOLONG;
        }
        char comp[1024];
        memcpy(comp, start, clen);
        comp[clen] = '\0';

        if (strcmp(comp, ".") == 0) {
            if (is_last) {
                leaf[0] = '.';
                leaf[1] = '\0';
                has_leaf = 1;
                break;
            }
            continue;
        }
        if (strcmp(comp, "..") == 0) {
            if (stack_len <= 1) {
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return WASI_ENOTCAPABLE;
            }
            close(dir_stack[--stack_len]);
            if (is_last) {
                leaf[0] = '.';
                leaf[1] = '\0';
                has_leaf = 1;
                break;
            }
            continue;
        }

        int cur_fd = dir_stack[stack_len - 1];
        struct stat st;
        int st_rc = fstatat(cur_fd, comp, &st, AT_SYMLINK_NOFOLLOW);

        if (is_last) {
            // If symlink and (follow_final || trailing_slash), expand it!
            if (st_rc == 0 && S_ISLNK(st.st_mode) && (follow_final || trailing_slash)) {
                sym_hops++;
                if (sym_hops > MAX_SYM_HOPS) {
                    for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                    return WASI_ELOOP;
                }
                char target[MAX_PATH_WORK];
                ssize_t tlen = readlinkat(cur_fd, comp, target, sizeof(target) - 2);
                if (tlen < 0) {
                    int we = posix_to_wasi_errno(errno);
                    for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                    return we;
                }
                target[tlen] = '\0';
                if (tlen > 0 && target[0] == '/') {
                    for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                    return WASI_ENOTCAPABLE;
                }
                if (trailing_slash && (tlen == 0 || target[tlen - 1] != '/')) {
                    target[tlen++] = '/';
                    target[tlen] = '\0';
                }
                if ((size_t)tlen >= sizeof(work)) {
                    for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                    return WASI_ENAMETOOLONG;
                }
                memcpy(work, target, (size_t)tlen + 1);
                pos = work;
                trailing_slash = (tlen > 0 && work[tlen - 1] == '/') ? 1 : trailing_slash;
                continue;
            }
            if (clen >= out_leaf_cap) {
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return WASI_ENAMETOOLONG;
            }
            memcpy(leaf, comp, clen + 1);
            has_leaf = 1;
            break;
        }

        // Intermediate component: MUST resolve to a directory (following symlinks inside sandbox).
        if (st_rc != 0) {
            int we = posix_to_wasi_errno(errno);
            for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
            return we;
        }
        if (S_ISLNK(st.st_mode)) {
            sym_hops++;
            if (sym_hops > MAX_SYM_HOPS) {
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return WASI_ELOOP;
            }
            char target[MAX_PATH_WORK];
            ssize_t tlen = readlinkat(cur_fd, comp, target, sizeof(target) - 1);
            if (tlen < 0) {
                int we = posix_to_wasi_errno(errno);
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return we;
            }
            target[tlen] = '\0';
            if (tlen > 0 && target[0] == '/') {
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return WASI_ENOTCAPABLE;
            }
            size_t rem_len = strlen(rest);
            if ((size_t)tlen + 1 + rem_len + 1 >= sizeof(work)) {
                for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
                return WASI_ENAMETOOLONG;
            }
            char next_work[MAX_PATH_WORK];
            memcpy(next_work, target, (size_t)tlen);
            next_work[tlen] = '/';
            memcpy(next_work + tlen + 1, rest, rem_len + 1);
            memcpy(work, next_work, (size_t)tlen + 1 + rem_len + 1);
            pos = work;
            continue;
        }
        if (!S_ISDIR(st.st_mode)) {
            for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
            return WASI_ENOTDIR;
        }
        int next_fd = openat(cur_fd, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        if (next_fd < 0) {
            int we = posix_to_wasi_errno(errno);
            for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
            return we;
        }
        if (stack_len >= MAX_COMP_STACK) {
            close(next_fd);
            for (int k = 1; k < stack_len; k++) close(dir_stack[k]);
            return WASI_ELOOP;
        }
        dir_stack[stack_len++] = next_fd;
        (void)had_slash_after;
    }

    int final_parent = dir_stack[stack_len - 1];
    int owned = (stack_len > 1) ? 1 : 0;
    for (int k = 1; k < stack_len - 1; k++) {
        close(dir_stack[k]);
    }
    if (!has_leaf) {
        leaf[0] = '.';
        leaf[1] = '\0';
    }
    *out_parent_fd = final_parent;
    *out_parent_owned = owned;
    strncpy(out_leaf, leaf, out_leaf_cap - 1);
    out_leaf[out_leaf_cap - 1] = '\0';
    *out_trailing_slash = trailing_slash;
    return WASI_ESUCCESS;
}

// --- Exported FFI API for `wasi/preview1/preview1.taut` ---

int64_t taut_wasi_open_preopen_dir(const uint8_t *path_ptr, int64_t path_len) {
    char *p = copy_cstr(path_ptr, path_len);
    if (!p) return -WASI_EINVAL;
    int fd = open(p, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    int e = errno;
    free(p);
    if (fd < 0) return -posix_to_wasi_errno(e);
    return (int64_t)fd;
}

void taut_wasi_close_fd(int64_t host_fd) {
    if (host_fd >= 0) close((int)host_fd);
}

// mode_flags: bit0=want_read, bit1=want_write
// Returns >= 0 (new host_fd) or < 0 (-wasi_errno).
int64_t taut_wasi_path_open(
    int64_t base_dirfd,
    int64_t dirflags,
    const uint8_t *rel_ptr,
    int64_t rel_len,
    int64_t oflags,
    int64_t fdflags,
    int64_t want_read,
    int64_t want_write,
    uint8_t *out_is_dir
) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int follow = (dirflags & 1) ? 1 : 0;
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, follow, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return -rc;

    int want_dir = (oflags & WASI_O_DIRECTORY) ? 1 : 0;
    int want_creat = (oflags & WASI_O_CREAT) ? 1 : 0;
    int want_excl = (oflags & WASI_O_EXCL) ? 1 : 0;
    int want_trunc = (oflags & WASI_O_TRUNC) ? 1 : 0;

    // Stat target (NOFOLLOW because resolve_sandboxed already expanded symlink if follow==1!)
    struct stat st;
    int exists = (fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0) ? 1 : 0;
    if (exists && S_ISLNK(st.st_mode)) {
        // follow == 0 and target is a symlink!
        if (owned) close(parent_fd);
        if (want_dir) return -WASI_ENOTDIR;
        return -WASI_ELOOP;
    }

    int is_dir = (exists && S_ISDIR(st.st_mode)) ? 1 : 0;
    if (trailing_slash) {
        if (exists && !is_dir) {
            if (owned) close(parent_fd);
            return -WASI_ENOTDIR;
        }
        if (!exists) {
            if (owned) close(parent_fd);
            return -WASI_ENOENT;
        }
    }

    if (want_dir || is_dir) {
        if (!exists) {
            if (owned) close(parent_fd);
            return -WASI_ENOENT;
        }
        if (!is_dir) {
            if (owned) close(parent_fd);
            return -WASI_ENOTDIR;
        }
        if (want_write || want_creat || want_trunc) {
            if (owned) close(parent_fd);
            return -WASI_EISDIR;
        }
        int nfd = openat(parent_fd, leaf, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int e = errno;
        if (owned) close(parent_fd);
        if (nfd < 0) return -posix_to_wasi_errno(e);
        if (out_is_dir) *out_is_dir = 1;
        return (int64_t)nfd;
    }

    // Regular file open
    int acc = O_RDONLY;
    if (want_read && (want_write || want_trunc)) acc = O_RDWR;
    else if (want_write || want_trunc) acc = O_WRONLY;

    int flags = acc | O_NOFOLLOW | O_CLOEXEC;
    if (want_creat) flags |= O_CREAT;
    if (want_excl) flags |= O_EXCL;
    if (want_trunc) flags |= O_TRUNC;
    if (fdflags & WASI_FDFLAG_APPEND) flags |= O_APPEND;
    if (fdflags & WASI_FDFLAG_NONBLOCK) flags |= O_NONBLOCK;

    int nfd = openat(parent_fd, leaf, flags, 0666);
    int e = errno;
    if (owned) close(parent_fd);
    if (nfd < 0) return -posix_to_wasi_errno(e);
    if (out_is_dir) *out_is_dir = 0;
    return (int64_t)nfd;
}

int64_t taut_wasi_fd_read(int64_t host_fd, uint8_t *dst, int64_t len) {
    if (len == 0) return 0;
    ssize_t r = read((int)host_fd, dst, (size_t)len);
    if (r < 0) return -posix_to_wasi_errno(errno);
    return (int64_t)r;
}

int64_t taut_wasi_fd_pread(int64_t host_fd, uint8_t *dst, int64_t len, int64_t off) {
    if (len == 0) return 0;
    ssize_t r = pread((int)host_fd, dst, (size_t)len, (off_t)off);
    if (r < 0) return -posix_to_wasi_errno(errno);
    return (int64_t)r;
}

int64_t taut_wasi_fd_write(int64_t host_fd, const uint8_t *src, int64_t len) {
    if (len == 0) return 0;
    ssize_t w = write((int)host_fd, src, (size_t)len);
    if (w < 0) return -posix_to_wasi_errno(errno);
    return (int64_t)w;
}

int64_t taut_wasi_fd_pwrite(int64_t host_fd, const uint8_t *src, int64_t len, int64_t off) {
    if (len == 0) return 0;
    ssize_t w = pwrite((int)host_fd, src, (size_t)len, (off_t)off);
    if (w < 0) return -posix_to_wasi_errno(errno);
    return (int64_t)w;
}

int64_t taut_wasi_fd_seek(int64_t host_fd, int64_t delta, int64_t whence) {
    int w = SEEK_SET;
    if (whence == 1) w = SEEK_CUR;
    else if (whence == 2) w = SEEK_END;
    else if (whence != 0) return -WASI_EINVAL;
    off_t r = lseek((int)host_fd, (off_t)delta, w);
    if (r < 0) return -posix_to_wasi_errno(errno);
    return (int64_t)r;
}

int64_t taut_wasi_fd_set_flags(int64_t host_fd, int64_t fdflags) {
    int cur = fcntl((int)host_fd, F_GETFL);
    if (cur < 0) return posix_to_wasi_errno(errno);
    int next = cur & ~(O_APPEND | O_NONBLOCK);
    if (fdflags & WASI_FDFLAG_APPEND) next |= O_APPEND;
    if (fdflags & WASI_FDFLAG_NONBLOCK) next |= O_NONBLOCK;
    if (fcntl((int)host_fd, F_SETFL, next) < 0) return posix_to_wasi_errno(errno);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_fd_stat(int64_t host_fd, uint8_t *out64) {
    struct stat st;
    if (fstat((int)host_fd, &st) < 0) return posix_to_wasi_errno(errno);
    fill_wasi_filestat64(&st, out64);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_fd_set_size(int64_t host_fd, int64_t new_size) {
    if (ftruncate((int)host_fd, (off_t)new_size) < 0) return posix_to_wasi_errno(errno);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_fd_allocate(int64_t host_fd, int64_t offset, int64_t len) {
    struct stat st;
    if (fstat((int)host_fd, &st) < 0) return posix_to_wasi_errno(errno);
    int64_t end = offset + len;
    if (end > (int64_t)st.st_size) {
        if (ftruncate((int)host_fd, (off_t)end) < 0) return posix_to_wasi_errno(errno);
    }
    return WASI_ESUCCESS;
}

static int build_timespecs(uint64_t atim, uint64_t mtim, int64_t fst_flags, struct timespec ts[2]) {
    if ((fst_flags & ~(WASI_FSTFLAGS_ATIM | WASI_FSTFLAGS_ATIM_NOW | WASI_FSTFLAGS_MTIM | WASI_FSTFLAGS_MTIM_NOW)) != 0) {
        return WASI_EINVAL;
    }
    if ((fst_flags & WASI_FSTFLAGS_ATIM) && (fst_flags & WASI_FSTFLAGS_ATIM_NOW)) return WASI_EINVAL;
    if ((fst_flags & WASI_FSTFLAGS_MTIM) && (fst_flags & WASI_FSTFLAGS_MTIM_NOW)) return WASI_EINVAL;

    if (fst_flags & WASI_FSTFLAGS_ATIM_NOW) {
        ts[0].tv_sec = 0; ts[0].tv_nsec = UTIME_NOW;
    } else if (fst_flags & WASI_FSTFLAGS_ATIM) {
        ts[0].tv_sec = (time_t)(atim / 1000000000ULL);
        ts[0].tv_nsec = (long)(atim % 1000000000ULL);
    } else {
        ts[0].tv_sec = 0; ts[0].tv_nsec = UTIME_OMIT;
    }

    if (fst_flags & WASI_FSTFLAGS_MTIM_NOW) {
        ts[1].tv_sec = 0; ts[1].tv_nsec = UTIME_NOW;
    } else if (fst_flags & WASI_FSTFLAGS_MTIM) {
        ts[1].tv_sec = (time_t)(mtim / 1000000000ULL);
        ts[1].tv_nsec = (long)(mtim % 1000000000ULL);
    } else {
        ts[1].tv_sec = 0; ts[1].tv_nsec = UTIME_OMIT;
    }
    return WASI_ESUCCESS;
}

int64_t taut_wasi_fd_set_times(int64_t host_fd, uint64_t atim, uint64_t mtim, int64_t fst_flags) {
    struct timespec ts[2];
    int v = build_timespecs(atim, mtim, fst_flags, ts);
    if (v != WASI_ESUCCESS) return v;
    if (futimens((int)host_fd, ts) < 0) return posix_to_wasi_errno(errno);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_stat(int64_t base_dirfd, int64_t dirflags, const uint8_t *rel_ptr, int64_t rel_len, uint8_t *out64) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int follow = (dirflags & 1) ? 1 : 0;
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, follow, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    struct stat st;
    int r = fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW);
    int e = errno;
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    if (trailing_slash && !S_ISDIR(st.st_mode)) return WASI_ENOTDIR;
    fill_wasi_filestat64(&st, out64);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_set_times(int64_t base_dirfd, int64_t dirflags, const uint8_t *rel_ptr, int64_t rel_len, uint64_t atim, uint64_t mtim, int64_t fst_flags) {
    struct timespec ts[2];
    int v = build_timespecs(atim, mtim, fst_flags, ts);
    if (v != WASI_ESUCCESS) return v;
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int follow = (dirflags & 1) ? 1 : 0;
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, follow, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    struct stat st;
    if (trailing_slash) {
        if (fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW) < 0) {
            int e = errno;
            if (owned) close(parent_fd);
            return posix_to_wasi_errno(e);
        }
        if (!S_ISDIR(st.st_mode)) {
            if (owned) close(parent_fd);
            return WASI_ENOTDIR;
        }
    }
    int r = utimensat(parent_fd, leaf, ts, AT_SYMLINK_NOFOLLOW);
    int e = errno;
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_mkdir(int64_t base_dirfd, const uint8_t *rel_ptr, int64_t rel_len) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, 0, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    int r = mkdirat(parent_fd, leaf, 0777);
    int e = errno;
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_rmdir(int64_t base_dirfd, const uint8_t *rel_ptr, int64_t rel_len) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, 0, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    struct stat st;
    if (fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW) < 0) {
        int e = errno;
        if (owned) close(parent_fd);
        return posix_to_wasi_errno(e);
    }
    if (!S_ISDIR(st.st_mode)) {
        if (owned) close(parent_fd);
        return WASI_ENOTDIR;
    }
    int r = unlinkat(parent_fd, leaf, AT_REMOVEDIR);
    int e = errno;
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_unlink(int64_t base_dirfd, const uint8_t *rel_ptr, int64_t rel_len) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, 0, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    struct stat st;
    if (fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW) < 0) {
        int e = errno;
        if (owned) close(parent_fd);
        return posix_to_wasi_errno(e);
    }
    if (S_ISDIR(st.st_mode)) {
        if (owned) close(parent_fd);
        return WASI_EISDIR;
    }
    if (trailing_slash) {
        if (owned) close(parent_fd);
        return WASI_ENOTDIR;
    }
    int r = unlinkat(parent_fd, leaf, 0);
    int e = errno;
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_rename(
    int64_t old_base_fd, const uint8_t *old_ptr, int64_t old_len,
    int64_t new_base_fd, const uint8_t *new_ptr, int64_t new_len
) {
    int old_pfd = -1, old_owned = 0, old_ts = 0;
    int new_pfd = -1, new_owned = 0, new_ts = 0;
    char old_leaf[1024], new_leaf[1024];
    int rc = resolve_sandboxed((int)old_base_fd, old_ptr, old_len, 0, &old_pfd, &old_owned, old_leaf, sizeof(old_leaf), &old_ts);
    if (rc != WASI_ESUCCESS) return rc;
    rc = resolve_sandboxed((int)new_base_fd, new_ptr, new_len, 0, &new_pfd, &new_owned, new_leaf, sizeof(new_leaf), &new_ts);
    if (rc != WASI_ESUCCESS) {
        if (old_owned) close(old_pfd);
        return rc;
    }
    struct stat old_st;
    if (fstatat(old_pfd, old_leaf, &old_st, AT_SYMLINK_NOFOLLOW) < 0) {
        int e = errno;
        if (old_owned) close(old_pfd);
        if (new_owned) close(new_pfd);
        return posix_to_wasi_errno(e);
    }
    if ((old_ts || new_ts) && !S_ISDIR(old_st.st_mode)) {
        if (old_owned) close(old_pfd);
        if (new_owned) close(new_pfd);
        return WASI_ENOTDIR;
    }
    int r = renameat(old_pfd, old_leaf, new_pfd, new_leaf);
    int e = errno;
    if (old_owned) close(old_pfd);
    if (new_owned) close(new_pfd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_symlink(
    const uint8_t *old_ptr, int64_t old_len,
    int64_t base_dirfd, const uint8_t *new_ptr, int64_t new_len
) {
    if (old_len <= 0 || has_embedded_nul(old_ptr, old_len)) return WASI_EINVAL;
    if (old_ptr[0] == '/') return WASI_ENOTCAPABLE;
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int rc = resolve_sandboxed((int)base_dirfd, new_ptr, new_len, 0, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    if (trailing_slash) {
        struct stat st;
        int ex = (fstatat(parent_fd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0);
        if (owned) close(parent_fd);
        if (ex && S_ISDIR(st.st_mode)) return WASI_EEXIST;
        if (ex) return WASI_ENOTDIR;
        return WASI_ENOENT;
    }
    char *target = copy_cstr(old_ptr, old_len);
    if (!target) {
        if (owned) close(parent_fd);
        return WASI_EINVAL;
    }
    int r = symlinkat(target, parent_fd, leaf);
    int e = errno;
    free(target);
    if (owned) close(parent_fd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_readlink(
    int64_t base_dirfd, const uint8_t *rel_ptr, int64_t rel_len,
    uint8_t *buf_ptr, int64_t buf_len, uint8_t *out_used8
) {
    int parent_fd = -1, owned = 0, trailing_slash = 0;
    char leaf[1024];
    int rc = resolve_sandboxed((int)base_dirfd, rel_ptr, rel_len, 0, &parent_fd, &owned, leaf, sizeof(leaf), &trailing_slash);
    if (rc != WASI_ESUCCESS) return rc;
    if (trailing_slash) {
        if (owned) close(parent_fd);
        return WASI_ENOTDIR;
    }
    char tmp[MAX_PATH_WORK];
    ssize_t n = readlinkat(parent_fd, leaf, tmp, sizeof(tmp));
    int e = errno;
    if (owned) close(parent_fd);
    if (n < 0) return posix_to_wasi_errno(e);
    int64_t take = (n < buf_len) ? (int64_t)n : buf_len;
    if (take > 0) memcpy(buf_ptr, tmp, (size_t)take);
    if (out_used8) {
        uint64_t u = (uint64_t)take;
        memcpy(out_used8, &u, 8);
    }
    return WASI_ESUCCESS;
}

int64_t taut_wasi_path_link(
    int64_t old_base_fd, int64_t old_flags, const uint8_t *old_ptr, int64_t old_len,
    int64_t new_base_fd, const uint8_t *new_ptr, int64_t new_len
) {
    int old_pfd = -1, old_owned = 0, old_ts = 0;
    int new_pfd = -1, new_owned = 0, new_ts = 0;
    char old_leaf[1024], new_leaf[1024];
    int follow = (old_flags & 1) ? 1 : 0;
    int rc = resolve_sandboxed((int)old_base_fd, old_ptr, old_len, follow, &old_pfd, &old_owned, old_leaf, sizeof(old_leaf), &old_ts);
    if (rc != WASI_ESUCCESS) return rc;
    rc = resolve_sandboxed((int)new_base_fd, new_ptr, new_len, 0, &new_pfd, &new_owned, new_leaf, sizeof(new_leaf), &new_ts);
    if (rc != WASI_ESUCCESS) {
        if (old_owned) close(old_pfd);
        return rc;
    }
    if (old_ts || new_ts) {
        if (old_owned) close(old_pfd);
        if (new_owned) close(new_pfd);
        return WASI_ENOENT;
    }
    int r = linkat(old_pfd, old_leaf, new_pfd, new_leaf, 0);
    int e = errno;
    if (old_owned) close(old_pfd);
    if (new_owned) close(new_pfd);
    if (r < 0) return posix_to_wasi_errno(e);
    return WASI_ESUCCESS;
}

// Readdir into caller-supplied flat WASI dirent buffer!
// Returns WASI errno, sets *out_used to bytes written.
int64_t taut_wasi_fd_readdir(
    int64_t host_fd, uint8_t *buf, int64_t buf_len, uint64_t cookie, uint8_t *out_used8
) {
    int dup_fd = dup((int)host_fd);
    if (dup_fd < 0) return posix_to_wasi_errno(errno);
    lseek(dup_fd, 0, SEEK_SET);
    DIR *dir = fdopendir(dup_fd);
    if (!dir) {
        int e = errno;
        close(dup_fd);
        return posix_to_wasi_errno(e);
    }
    int64_t written = 0;
    uint64_t idx = 0;
    struct dirent *ent;
    while ((ent = readdir(dir)) != NULL) {
        if (idx < cookie) {
            idx++;
            continue;
        }
        const char *nm = ent->d_name;
        uint32_t namlen = (uint32_t)strlen(nm);
        uint64_t d_next = idx + 1;
        uint64_t d_ino = (uint64_t)ent->d_ino;
        uint8_t d_type = WASI_FT_UNKNOWN;
        struct stat st;
        if (fstatat((int)host_fd, nm, &st, AT_SYMLINK_NOFOLLOW) == 0) {
            d_type = mode_to_wasi_ft(st.st_mode);
            d_ino = (uint64_t)st.st_ino;
        }
        uint8_t hdr[24];
        memset(hdr, 0, sizeof(hdr));
        memcpy(hdr + 0, &d_next, 8);
        memcpy(hdr + 8, &d_ino, 8);
        memcpy(hdr + 16, &namlen, 4);
        hdr[20] = d_type;

        int64_t rem = buf_len - written;
        if (rem <= 0) break;
        int64_t take_h = (rem < 24) ? rem : 24;
        memcpy(buf + written, hdr, (size_t)take_h);
        written += take_h;

        rem = buf_len - written;
        if (rem <= 0) break;
        int64_t take_n = (rem < (int64_t)namlen) ? rem : (int64_t)namlen;
        if (take_n > 0) memcpy(buf + written, nm, (size_t)take_n);
        written += take_n;
        idx++;
        if (written >= buf_len) break;
    }
    closedir(dir);
    if (out_used8) {
        uint64_t u = (uint64_t)written;
        memcpy(out_used8, &u, 8);
    }
    return WASI_ESUCCESS;
}
