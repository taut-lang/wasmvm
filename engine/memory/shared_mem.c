// Audited C11 Shared Linear Memory, Lock-Free Hardware Atomics, and POSIX Futex/Condvar Wait Queue.
// Used exclusively when `LinearMemory.shared_handle != 0` (`wasi-threads` / shared Wasm memory).
// Single-threaded private memories bypass this module completely (0 overhead).

#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#define SHM_MAX_WAITERS 512

typedef struct shm_waiter {
    int active;
    uint64_t addr;
    int woken;
} shm_waiter_t;

typedef struct taut_wasm_shm {
    uint8_t *base;
    uint64_t cur_len;
    uint64_t max_bytes;
    uint64_t page_bytes;
    uint8_t *mod_bytes;
    int64_t mod_len;

    pthread_mutex_t mu;
    pthread_cond_t wait_cv;
    pthread_cond_t done_cv;
    shm_waiter_t waiters[SHM_MAX_WAITERS];

    int32_t max_threads;
    int32_t active_threads;
    int32_t next_tid;
    int32_t cancel_flag;
    int32_t exit_set;
    int32_t exit_code;
} taut_wasm_shm_t;

int64_t taut_shm_create(
    int64_t init_bytes,
    int64_t max_bytes,
    int64_t page_bytes,
    const uint8_t *mod_ptr,
    int64_t mod_len,
    int64_t max_threads
) {
    if (init_bytes < 0 || max_bytes < init_bytes || page_bytes <= 0) return 0;
    uint64_t reserve = (uint64_t)max_bytes;
    if (reserve == 0) reserve = 4096;
    void *mem = mmap(NULL, (size_t)reserve, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (mem == MAP_FAILED) return 0;

    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)calloc(1, sizeof(taut_wasm_shm_t));
    if (!shm) {
        munmap(mem, (size_t)reserve);
        return 0;
    }
    shm->base = (uint8_t *)mem;
    shm->cur_len = (uint64_t)init_bytes;
    shm->max_bytes = (uint64_t)max_bytes;
    shm->page_bytes = (uint64_t)page_bytes;
    shm->max_threads = (max_threads > 0) ? (int32_t)max_threads : 256;
    shm->active_threads = 1; // main thread
    shm->next_tid = 1;

    if (mod_ptr && mod_len > 0) {
        shm->mod_bytes = (uint8_t *)malloc((size_t)mod_len);
        if (shm->mod_bytes) {
            memcpy(shm->mod_bytes, mod_ptr, (size_t)mod_len);
            shm->mod_len = mod_len;
        }
    }
    pthread_mutex_init(&shm->mu, NULL);
    pthread_cond_init(&shm->wait_cv, NULL);
    pthread_cond_init(&shm->done_cv, NULL);
    return (int64_t)(uintptr_t)shm;
}

void taut_shm_free(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm) return;
    pthread_cond_destroy(&shm->wait_cv);
    pthread_cond_destroy(&shm->done_cv);
    pthread_mutex_destroy(&shm->mu);
    if (shm->mod_bytes) free(shm->mod_bytes);
    if (shm->base) {
        uint64_t reserve = shm->max_bytes ? shm->max_bytes : 4096;
        munmap(shm->base, (size_t)reserve);
    }
    free(shm);
}

int64_t taut_shm_byte_len(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm) return 0;
    return (int64_t)__atomic_load_n(&shm->cur_len, __ATOMIC_SEQ_CST);
}

int64_t taut_shm_grow(int64_t handle, int64_t delta_pages) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm || delta_pages < 0) return -1;
    pthread_mutex_lock(&shm->mu);
    uint64_t cur = __atomic_load_n(&shm->cur_len, __ATOMIC_SEQ_CST);
    uint64_t cur_pages = cur / shm->page_bytes;
    uint64_t add = (uint64_t)delta_pages * shm->page_bytes;
    if (add > shm->max_bytes || cur > shm->max_bytes - add) {
        pthread_mutex_unlock(&shm->mu);
        return -1;
    }
    __atomic_store_n(&shm->cur_len, cur + add, __ATOMIC_SEQ_CST);
    pthread_mutex_unlock(&shm->mu);
    return (int64_t)cur_pages;
}

uint8_t taut_shm_load_u8(int64_t handle, int64_t idx) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    return __atomic_load_n(shm->base + idx, __ATOMIC_SEQ_CST);
}

uint16_t taut_shm_load_u16(int64_t handle, int64_t idx) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 1) == 0) {
        return __atomic_load_n((uint16_t *)(shm->base + idx), __ATOMIC_SEQ_CST);
    }
    uint16_t v = 0;
    memcpy(&v, shm->base + idx, 2);
    return v;
}

uint32_t taut_shm_load_u32(int64_t handle, int64_t idx) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 3) == 0) {
        return __atomic_load_n((uint32_t *)(shm->base + idx), __ATOMIC_SEQ_CST);
    }
    uint32_t v = 0;
    memcpy(&v, shm->base + idx, 4);
    return v;
}

uint64_t taut_shm_load_u64(int64_t handle, int64_t idx) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 7) == 0) {
        return __atomic_load_n((uint64_t *)(shm->base + idx), __ATOMIC_SEQ_CST);
    }
    uint64_t v = 0;
    memcpy(&v, shm->base + idx, 8);
    return v;
}

void taut_shm_store_u8(int64_t handle, int64_t idx, uint8_t val) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    __atomic_store_n(shm->base + idx, val, __ATOMIC_SEQ_CST);
}

void taut_shm_store_u16(int64_t handle, int64_t idx, uint16_t val) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 1) == 0) {
        __atomic_store_n((uint16_t *)(shm->base + idx), val, __ATOMIC_SEQ_CST);
    } else {
        memcpy(shm->base + idx, &val, 2);
    }
}

void taut_shm_store_u32(int64_t handle, int64_t idx, uint32_t val) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 3) == 0) {
        __atomic_store_n((uint32_t *)(shm->base + idx), val, __ATOMIC_SEQ_CST);
    } else {
        memcpy(shm->base + idx, &val, 4);
    }
}

void taut_shm_store_u64(int64_t handle, int64_t idx, uint64_t val) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if ((idx & 7) == 0) {
        __atomic_store_n((uint64_t *)(shm->base + idx), val, __ATOMIC_SEQ_CST);
    } else {
        memcpy(shm->base + idx, &val, 8);
    }
}

void taut_shm_write_slice(int64_t handle, int64_t dst, const uint8_t *src, int64_t cnt) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (cnt > 0) memcpy(shm->base + dst, src, (size_t)cnt);
}

void taut_shm_read_slice(int64_t handle, int64_t src, uint8_t *dst, int64_t cnt) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (cnt > 0) memcpy(dst, shm->base + src, (size_t)cnt);
}

void taut_shm_fill(int64_t handle, int64_t dst, uint8_t val, int64_t cnt) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (cnt > 0) memset(shm->base + dst, val, (size_t)cnt);
}

void taut_shm_copy_within(int64_t handle, int64_t dst, int64_t src, int64_t cnt) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (cnt > 0) memmove(shm->base + dst, shm->base + src, (size_t)cnt);
}

// kind: 0=add, 1=sub, 2=and, 3=or, 4=xor, 5=xchg
uint64_t taut_shm_rmw(int64_t handle, int64_t idx, int64_t width, int64_t kind, uint64_t rhs) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (width == 1) {
        uint8_t *p = shm->base + idx;
        uint8_t r = (uint8_t)rhs;
        switch (kind) {
            case 0: return __atomic_fetch_add(p, r, __ATOMIC_SEQ_CST);
            case 1: return __atomic_fetch_sub(p, r, __ATOMIC_SEQ_CST);
            case 2: return __atomic_fetch_and(p, r, __ATOMIC_SEQ_CST);
            case 3: return __atomic_fetch_or(p, r, __ATOMIC_SEQ_CST);
            case 4: return __atomic_fetch_xor(p, r, __ATOMIC_SEQ_CST);
            default: return __atomic_exchange_n(p, r, __ATOMIC_SEQ_CST);
        }
    } else if (width == 2) {
        uint16_t *p = (uint16_t *)(shm->base + idx);
        uint16_t r = (uint16_t)rhs;
        switch (kind) {
            case 0: return __atomic_fetch_add(p, r, __ATOMIC_SEQ_CST);
            case 1: return __atomic_fetch_sub(p, r, __ATOMIC_SEQ_CST);
            case 2: return __atomic_fetch_and(p, r, __ATOMIC_SEQ_CST);
            case 3: return __atomic_fetch_or(p, r, __ATOMIC_SEQ_CST);
            case 4: return __atomic_fetch_xor(p, r, __ATOMIC_SEQ_CST);
            default: return __atomic_exchange_n(p, r, __ATOMIC_SEQ_CST);
        }
    } else if (width == 4) {
        uint32_t *p = (uint32_t *)(shm->base + idx);
        uint32_t r = (uint32_t)rhs;
        switch (kind) {
            case 0: return __atomic_fetch_add(p, r, __ATOMIC_SEQ_CST);
            case 1: return __atomic_fetch_sub(p, r, __ATOMIC_SEQ_CST);
            case 2: return __atomic_fetch_and(p, r, __ATOMIC_SEQ_CST);
            case 3: return __atomic_fetch_or(p, r, __ATOMIC_SEQ_CST);
            case 4: return __atomic_fetch_xor(p, r, __ATOMIC_SEQ_CST);
            default: return __atomic_exchange_n(p, r, __ATOMIC_SEQ_CST);
        }
    } else {
        uint64_t *p = (uint64_t *)(shm->base + idx);
        switch (kind) {
            case 0: return __atomic_fetch_add(p, rhs, __ATOMIC_SEQ_CST);
            case 1: return __atomic_fetch_sub(p, rhs, __ATOMIC_SEQ_CST);
            case 2: return __atomic_fetch_and(p, rhs, __ATOMIC_SEQ_CST);
            case 3: return __atomic_fetch_or(p, rhs, __ATOMIC_SEQ_CST);
            case 4: return __atomic_fetch_xor(p, rhs, __ATOMIC_SEQ_CST);
            default: return __atomic_exchange_n(p, rhs, __ATOMIC_SEQ_CST);
        }
    }
}

uint64_t taut_shm_cmpxchg(int64_t handle, int64_t idx, int64_t width, uint64_t expected, uint64_t repl) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (width == 1) {
        uint8_t exp = (uint8_t)expected;
        __atomic_compare_exchange_n(shm->base + idx, &exp, (uint8_t)repl, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return exp;
    } else if (width == 2) {
        uint16_t exp = (uint16_t)expected;
        __atomic_compare_exchange_n((uint16_t *)(shm->base + idx), &exp, (uint16_t)repl, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return exp;
    } else if (width == 4) {
        uint32_t exp = (uint32_t)expected;
        __atomic_compare_exchange_n((uint32_t *)(shm->base + idx), &exp, (uint32_t)repl, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return exp;
    } else {
        uint64_t exp = expected;
        __atomic_compare_exchange_n((uint64_t *)(shm->base + idx), &exp, repl, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
        return exp;
    }
}

// Returns: 0 = woken by notify, 1 = not-equal, 2 = timed-out, -1 = process cancelled/exited
int64_t taut_shm_wait(int64_t handle, int64_t idx, int64_t is64, uint64_t expected, int64_t timeout_ns) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    pthread_mutex_lock(&shm->mu);
    if (__atomic_load_n(&shm->cancel_flag, __ATOMIC_SEQ_CST)) {
        pthread_mutex_unlock(&shm->mu);
        return -1;
    }
    int eq = 0;
    if (is64) {
        uint64_t cur = __atomic_load_n((uint64_t *)(shm->base + idx), __ATOMIC_SEQ_CST);
        eq = (cur == expected);
    } else {
        uint32_t cur = __atomic_load_n((uint32_t *)(shm->base + idx), __ATOMIC_SEQ_CST);
        eq = (cur == (uint32_t)expected);
    }
    if (!eq) {
        pthread_mutex_unlock(&shm->mu);
        return 1;
    }
    if (timeout_ns == 0) {
        pthread_mutex_unlock(&shm->mu);
        return 2;
    }

    int slot = -1;
    for (int i = 0; i < SHM_MAX_WAITERS; i++) {
        if (!shm->waiters[i].active) {
            slot = i;
            shm->waiters[i].active = 1;
            shm->waiters[i].addr = (uint64_t)idx;
            shm->waiters[i].woken = 0;
            break;
        }
    }
    if (slot < 0) {
        pthread_mutex_unlock(&shm->mu);
        return 2;
    }

    struct timespec abs_ts;
    int has_timeout = (timeout_ns > 0);
    if (has_timeout) {
        clock_gettime(CLOCK_REALTIME, &abs_ts);
        int64_t add_sec = timeout_ns / 1000000000LL;
        int64_t add_nsec = timeout_ns % 1000000000LL;
        abs_ts.tv_sec += (time_t)add_sec;
        abs_ts.tv_nsec += (long)add_nsec;
        if (abs_ts.tv_nsec >= 1000000000L) {
            abs_ts.tv_sec += 1;
            abs_ts.tv_nsec -= 1000000000L;
        }
    }

    int64_t res = 0;
    while (!shm->waiters[slot].woken) {
        if (__atomic_load_n(&shm->cancel_flag, __ATOMIC_SEQ_CST)) {
            res = -1;
            break;
        }
        int r = has_timeout
            ? pthread_cond_timedwait(&shm->wait_cv, &shm->mu, &abs_ts)
            : pthread_cond_wait(&shm->wait_cv, &shm->mu);
        if (r == ETIMEDOUT && !shm->waiters[slot].woken) {
            res = 2;
            break;
        }
    }
    shm->waiters[slot].active = 0;
    pthread_mutex_unlock(&shm->mu);
    return res;
}

int64_t taut_shm_notify(int64_t handle, int64_t idx, uint32_t count) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    pthread_mutex_lock(&shm->mu);
    uint32_t woken = 0;
    for (int i = 0; i < SHM_MAX_WAITERS && woken < count; i++) {
        if (shm->waiters[i].active && !shm->waiters[i].woken && shm->waiters[i].addr == (uint64_t)idx) {
            shm->waiters[i].woken = 1;
            woken++;
        }
    }
    if (woken > 0) {
        pthread_cond_broadcast(&shm->wait_cv);
    }
    pthread_mutex_unlock(&shm->mu);
    return (int64_t)woken;
}

int64_t taut_shm_try_spawn(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    pthread_mutex_lock(&shm->mu);
    if (shm->cancel_flag || shm->active_threads >= shm->max_threads) {
        pthread_mutex_unlock(&shm->mu);
        return -1;
    }
    int32_t tid = shm->next_tid++;
    if (tid <= 0) tid = 1;
    shm->active_threads++;
    pthread_mutex_unlock(&shm->mu);
    return (int64_t)tid;
}

void taut_shm_thread_done(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    pthread_mutex_lock(&shm->mu);
    if (shm->active_threads > 0) shm->active_threads--;
    pthread_cond_broadcast(&shm->done_cv);
    pthread_mutex_unlock(&shm->mu);
}

void taut_shm_request_exit(int64_t handle, int64_t code) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    pthread_mutex_lock(&shm->mu);
    if (!shm->exit_set) {
        shm->exit_set = 1;
        shm->exit_code = (int32_t)code;
    }
    __atomic_store_n(&shm->cancel_flag, 1, __ATOMIC_SEQ_CST);
    pthread_cond_broadcast(&shm->wait_cv);
    pthread_mutex_unlock(&shm->mu);
}

int64_t taut_shm_is_cancelled(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    return shm ? (int64_t)__atomic_load_n(&shm->cancel_flag, __ATOMIC_ACQUIRE) : 0;
}

int64_t taut_shm_exit_code(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm) return 0;
    pthread_mutex_lock(&shm->mu);
    int64_t c = shm->exit_set ? (int64_t)shm->exit_code : 0;
    pthread_mutex_unlock(&shm->mu);
    return c;
}

// Block until process cancel_flag is set OR timeout_ns elapses. Returns 1 if cancelled, 0 if timed out.
int64_t taut_shm_wait_cancel(int64_t handle, int64_t timeout_ns) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm) return 0;
    pthread_mutex_lock(&shm->mu);
    if (__atomic_load_n(&shm->cancel_flag, __ATOMIC_SEQ_CST)) {
        pthread_mutex_unlock(&shm->mu);
        return 1;
    }
    struct timespec abs_ts;
    int has_timeout = (timeout_ns > 0);
    if (has_timeout) {
        clock_gettime(CLOCK_REALTIME, &abs_ts);
        int64_t add_sec = timeout_ns / 1000000000LL;
        int64_t add_nsec = timeout_ns % 1000000000LL;
        abs_ts.tv_sec += (time_t)add_sec;
        abs_ts.tv_nsec += (long)add_nsec;
        if (abs_ts.tv_nsec >= 1000000000L) {
            abs_ts.tv_sec += 1;
            abs_ts.tv_nsec -= 1000000000L;
        }
    }
    int cancelled = 0;
    while (!__atomic_load_n(&shm->cancel_flag, __ATOMIC_SEQ_CST)) {
        int r = has_timeout
            ? pthread_cond_timedwait(&shm->wait_cv, &shm->mu, &abs_ts)
            : pthread_cond_wait(&shm->wait_cv, &shm->mu);
        if (r == ETIMEDOUT) break;
    }
    cancelled = __atomic_load_n(&shm->cancel_flag, __ATOMIC_SEQ_CST) ? 1 : 0;
    pthread_mutex_unlock(&shm->mu);
    return cancelled;
}

void taut_shm_wait_all_workers(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (!shm) return;
    pthread_mutex_lock(&shm->mu);
    // Main thread is counted as 1 active thread; wait until active_threads <= 1!
    while (shm->active_threads > 1) {
        pthread_cond_wait(&shm->done_cv, &shm->mu);
    }
    pthread_mutex_unlock(&shm->mu);
}

int64_t taut_shm_mod_len(int64_t handle) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    return shm ? shm->mod_len : 0;
}

void taut_shm_mod_copy(int64_t handle, uint8_t *dst, int64_t cap) {
    taut_wasm_shm_t *shm = (taut_wasm_shm_t *)(uintptr_t)handle;
    if (shm && shm->mod_bytes && dst && cap > 0) {
        int64_t n = (shm->mod_len < cap) ? shm->mod_len : cap;
        memcpy(dst, shm->mod_bytes, (size_t)n);
    }
}
