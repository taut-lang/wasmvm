// Minimal Audited C11 W^X JIT Memory, 8GiB Virtual Guard-Page & Direct C-ABI Shim (TCB Boundary).
// Contains ZERO WebAssembly decoding, validation, compilation, or execution logic.
// All safety policies and linear typestate leases are enforced by Taut (`platform/native/native.taut`).

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <setjmp.h>
#include <sys/mman.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <pthread.h>
#include <crt_externs.h>
#include <libkern/OSCacheControl.h>
#if defined(__aarch64__)
#include <sys/sysctl.h>
#endif

#define TAUT_WASM_JIT_ARENA_BYTES (256u * 1024u * 1024u)

typedef struct jit_block {
    size_t start;
    size_t size;
    int used;
    struct jit_block *next;
} jit_block_t;

static pthread_mutex_t g_jit_lock = PTHREAD_MUTEX_INITIALIZER;
static void *g_jit_base = NULL;
static jit_block_t *g_jit_blocks = NULL;
#else
#include <pthread.h>
#endif

#define TAUT_WASM_GUARD_RESERVE_BYTES (8ULL * 1024ULL * 1024ULL * 1024ULL)
#define TAUT_WASM_GC_SLAB_BYTES       (32u * 1024u * 1024u)

typedef struct gc_slab_node {
    struct gc_slab_node *next;
    size_t bytes;
    uint8_t *base;
} gc_slab_node_t;

// Fixed-layout JIT Execution Context shared between Taut and emitted ARM64/AMD64 code.
// Every offset is 8-byte aligned and statically mirrored in `compiler/codegen/arm64_jit.taut`:
//   +0   (0x00): mem0_base       (uint8_t*)   8GiB PROT_NONE guarded reservation (active pages RW)
//   +8   (0x08): mem0_len        (uint64_t)   current accessible byte length
//   +16  (0x10): globals_ptr     (uint64_t*)  2 words per global: lo, hi
//   +24  (0x18): globals_len     (uint64_t)
//   +32  (0x20): gc_bump_ptr     (uint8_t*)   direct bump pointer into active WasmGC slab
//   +40  (0x28): gc_bump_end     (uint8_t*)   end of active WasmGC slab
//   +48  (0x30): gc_slow_fn      (uint64_t)   slow-path slab refill helper fn pointer
//   +56  (0x38): mem_grow_fn     (uint64_t)   memory.grow helper fn pointer
//   +64  (0x40): mem0_max_bytes  (uint64_t)   max byte limit for memory.grow
//   +72  (0x48): mem0_page_bytes (uint64_t)   65536 (or 1 for custom-page-sizes)
//   +80  (0x50): trap_code       (uint64_t)   0 = OK, non-zero = TrapCode
//   +88  (0x58): trap_offset     (uint64_t)
//   +96  (0x60): fuel_remaining  (int64_t)
//   +104 (0x68): cancel_flag     (uint64_t)
//   +112 (0x70): scratch_buf     (uint64_t*)
//   +120 (0x78): waiter_count    (uint64_t)   inline 0-waiter fast path for memory.atomic.notify
//   +128 (0x80): mem_fill_fn     (uint64_t)   memory.fill helper fn pointer
//   +136 (0x88): gc_slab_list    (gc_slab_node_t*)
//   +144 (0x90): mem0_is_guarded (uint64_t)   1 if 8GiB hardware guard pages active
typedef struct taut_wasm_jit_ctx {
    uint8_t *mem0_base;
    uint64_t mem0_len;
    uint64_t *globals_ptr;
    uint64_t globals_len;
    uint8_t *gc_bump_ptr;
    uint8_t *gc_bump_end;
    uint64_t gc_slow_fn;
    uint64_t mem_grow_fn;
    uint64_t mem0_max_bytes;
    uint64_t mem0_page_bytes;
    uint64_t trap_code;
    uint64_t trap_offset;
    int64_t fuel_remaining;
    uint64_t cancel_flag;
    uint64_t *scratch_buf;
    uint64_t waiter_count;
    uint64_t mem_fill_fn;
    gc_slab_node_t *gc_slab_list;
    uint64_t mem0_is_guarded;
} taut_wasm_jit_ctx_t;

// Hardware guard-page SIGSEGV/SIGBUS trap recovery (installed once via pthread_once).
static _Thread_local jmp_buf g_wasm_trap_env;
static _Thread_local taut_wasm_jit_ctx_t *g_wasm_trap_ctx = NULL;
static pthread_once_t g_trap_once = PTHREAD_ONCE_INIT;
static struct sigaction g_prev_sigsegv;
static struct sigaction g_prev_sigbus;

static void taut_wasm_fault_handler(int sig, siginfo_t *info, void *ucontext) {
    taut_wasm_jit_ctx_t *ctx = g_wasm_trap_ctx;
    if (ctx && ctx->mem0_is_guarded && ctx->mem0_base && info) {
        uintptr_t fault = (uintptr_t)info->si_addr;
        uintptr_t base = (uintptr_t)ctx->mem0_base;
        if (fault >= base && fault < base + (uintptr_t)TAUT_WASM_GUARD_RESERVE_BYTES) {
            ctx->trap_code = 5; // TrapCode.OutOfBoundsMemoryAccess
            _longjmp(g_wasm_trap_env, 1);
        }
    }
    // Not a Wasm guard-page fault: delegate to previous handler / default crash.
    struct sigaction *prev = (sig == SIGBUS) ? &g_prev_sigbus : &g_prev_sigsegv;
    if ((prev->sa_flags & SA_SIGINFO) && prev->sa_sigaction) {
        prev->sa_sigaction(sig, info, ucontext);
    } else if (prev->sa_handler != SIG_DFL && prev->sa_handler != SIG_IGN) {
        prev->sa_handler(sig);
    } else {
        signal(sig, SIG_DFL);
        raise(sig);
    }
}

static void taut_wasm_install_fault_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = taut_wasm_fault_handler;
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, &g_prev_sigsegv);
    sigaction(SIGBUS, &sa, &g_prev_sigbus);
}

// Allocate a new WasmGC bump slab and link it into `ctx->gc_slab_list` (freed on `ctx_free`).
static int taut_wasm_gc_add_slab(taut_wasm_jit_ctx_t *ctx, size_t min_bytes) {
    size_t sz = TAUT_WASM_GC_SLAB_BYTES;
    if (min_bytes > sz) sz = (min_bytes + 4095u) & ~(size_t)4095u;
    uint8_t *raw = (uint8_t *)malloc(sz);
    if (!raw) return 0;
    gc_slab_node_t *node = (gc_slab_node_t *)malloc(sizeof(gc_slab_node_t));
    if (!node) { free(raw); return 0; }
    node->base = raw;
    node->bytes = sz;
    node->next = ctx->gc_slab_list;
    ctx->gc_slab_list = node;
    ctx->gc_bump_ptr = raw;
    ctx->gc_bump_end = raw + sz;
    return 1;
}

// Slow-path bump allocation called directly from JIT code only when slab is full.
// Allocates `bytes` (multiple of 8, >= 8), writes 64-bit header word at +0, returns object ptr.
static uint64_t taut_wasm_gc_slow_alloc_helper(taut_wasm_jit_ctx_t *ctx, uint64_t bytes, uint64_t hdr_word) {
    if (!ctx || bytes < 8) return 0;
    if ((size_t)(ctx->gc_bump_end - ctx->gc_bump_ptr) < (size_t)bytes) {
        if (!taut_wasm_gc_add_slab(ctx, (size_t)bytes)) {
            ctx->trap_code = 13; // TrapCode.HeapExhausted
            return 0;
        }
    }
    uint8_t *p = ctx->gc_bump_ptr;
    ctx->gc_bump_ptr = p + bytes;
    *(uint64_t *)p = hdr_word;
    return (uint64_t)(uintptr_t)p;
}

// Native JIT `memory.grow(delta_pages)` helper (mprotect newly grown pages RW; OS zero-fills!).
static int64_t taut_wasm_mem_grow_helper(taut_wasm_jit_ctx_t *ctx, uint64_t delta_pages) {
    if (!ctx || ctx->mem0_page_bytes == 0) return -1;
    uint64_t old_pages = ctx->mem0_len / ctx->mem0_page_bytes;
    if (delta_pages == 0) return (int64_t)old_pages;
    if (delta_pages > 65536u) return -1;
    uint64_t add_bytes = delta_pages * ctx->mem0_page_bytes;
    uint64_t new_bytes = ctx->mem0_len + add_bytes;
    if (new_bytes < ctx->mem0_len || new_bytes > ctx->mem0_max_bytes) return -1;
    if (ctx->mem0_is_guarded) {
        if (new_bytes > (4ULL * 1024ULL * 1024ULL * 1024ULL)) return -1;
        if (mprotect(ctx->mem0_base + ctx->mem0_len, (size_t)add_bytes, PROT_READ | PROT_WRITE) != 0) {
            return -1;
        }
        ctx->mem0_len = new_bytes;
        return (int64_t)old_pages;
    }
    return -1;
}

// Native JIT `memory.fill(dst, val, len)` helper.
static void taut_wasm_mem_fill_helper(taut_wasm_jit_ctx_t *ctx, uint64_t dst, uint64_t val, uint64_t len) {
    if (!ctx) return;
    uint64_t d = dst & 0xFFFFFFFFull;
    uint64_t n = len & 0xFFFFFFFFull;
    if (d + n < d || d + n > ctx->mem0_len) {
        ctx->trap_code = 5; // TrapCode.OutOfBoundsMemoryAccess
        return;
    }
    if (n > 0) {
        memset(ctx->mem0_base + d, (int)(val & 0xFFu), (size_t)n);
    }
}

int64_t taut_wasm_wx_publish(const uint8_t *src, int64_t size) {
    if (!src || size <= 0) return 0;
#if defined(__APPLE__)
    size_t sz = (size_t)size;
    if (sz > TAUT_WASM_JIT_ARENA_BYTES) return 0;
    size_t needed = (sz + 63u) & ~(size_t)63u;
    pthread_mutex_lock(&g_jit_lock);
    if (!g_jit_base) {
        jit_block_t *first = (jit_block_t *)calloc(1, sizeof(jit_block_t));
        if (!first) { pthread_mutex_unlock(&g_jit_lock); return 0; }
        void *base = mmap(NULL, TAUT_WASM_JIT_ARENA_BYTES,
                          PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
        if (base == MAP_FAILED) { free(first); pthread_mutex_unlock(&g_jit_lock); return 0; }
        first->size = TAUT_WASM_JIT_ARENA_BYTES;
        g_jit_base = base;
        g_jit_blocks = first;
    }
    for (jit_block_t *b = g_jit_blocks; b; b = b->next) {
        if (b->used || b->size < needed) continue;
        if (b->size > needed) {
            jit_block_t *tail = (jit_block_t *)calloc(1, sizeof(jit_block_t));
            if (!tail) { pthread_mutex_unlock(&g_jit_lock); return 0; }
            tail->start = b->start + needed;
            tail->size = b->size - needed;
            tail->next = b->next;
            b->next = tail;
            b->size = needed;
        }
        b->used = 1;
        void *dest = (char *)g_jit_base + b->start;
        pthread_jit_write_protect_np(0);
        memcpy(dest, src, sz);
        sys_icache_invalidate(dest, sz);
        pthread_jit_write_protect_np(1);
        pthread_mutex_unlock(&g_jit_lock);
        return (int64_t)(uintptr_t)dest;
    }
    pthread_mutex_unlock(&g_jit_lock);
    return 0;
#else
    size_t sz = (size_t)size;
    void *p = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 0;
    memcpy(p, src, sz);
    __builtin___clear_cache((char *)p, (char *)p + sz);
    if (mprotect(p, sz, PROT_READ | PROT_EXEC) != 0) {
        munmap(p, sz);
        return 0;
    }
    return (int64_t)(uintptr_t)p;
#endif
}

void taut_wasm_wx_unpublish(int64_t addr, int64_t size) {
    if (addr == 0) return;
    void *code = (void *)(uintptr_t)addr;
#if defined(__APPLE__)
    (void)size;
    pthread_mutex_lock(&g_jit_lock);
    for (jit_block_t *b = g_jit_blocks; b; b = b->next) {
        if ((char *)g_jit_base + b->start == code) {
            b->used = 0;
            break;
        }
    }
    for (jit_block_t *b = g_jit_blocks; b && b->next; ) {
        jit_block_t *nxt = b->next;
        if (!b->used && !nxt->used) {
            b->size += nxt->size;
            b->next = nxt->next;
            free(nxt);
        } else {
            b = nxt;
        }
    }
    pthread_mutex_unlock(&g_jit_lock);
#else
    munmap(code, (size_t)size);
#endif
}

// Direct zero-cgo native JIT call trampoline:
// Signature: uint64_t fn(uint64_t arg0, uint64_t arg1, taut_wasm_jit_ctx_t *ctx)
// When `mem0_is_guarded == 0` (no linear memory), ZERO setjmp overhead — pure direct `blr`!
typedef uint64_t (*taut_wasm_entry2_fn)(uint64_t, uint64_t, taut_wasm_jit_ctx_t *);

uint64_t taut_wasm_jit_call2(int64_t fn_addr, uint64_t a0, uint64_t a1, int64_t ctx_addr) {
    taut_wasm_entry2_fn fn = (taut_wasm_entry2_fn)(uintptr_t)fn_addr;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || !ctx->mem0_is_guarded) {
        return fn(a0, a1, ctx);
    }
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx;
    g_wasm_trap_ctx = ctx;
    if (_setjmp(g_wasm_trap_env) == 0) {
        uint64_t r = fn(a0, a1, ctx);
        g_wasm_trap_ctx = prev;
        return r;
    }
    g_wasm_trap_ctx = prev;
    return 0;
}

int64_t taut_wasm_ctx_new_ex(int64_t mem_bytes, int64_t mem_max_bytes, int64_t page_bytes, int64_t num_globals, int64_t need_gc) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)calloc(1, sizeof(taut_wasm_jit_ctx_t));
    if (!ctx) return 0;
    ctx->mem0_page_bytes = (uint64_t)(page_bytes > 0 ? page_bytes : 65536);
    ctx->mem0_max_bytes = (uint64_t)(mem_max_bytes > 0 ? mem_max_bytes : (4ULL * 1024ULL * 1024ULL * 1024ULL));
    if (mem_bytes > 0 || mem_max_bytes > 0) {
        if (ctx->mem0_page_bytes == 65536u && ((uint64_t)mem_bytes % 65536u) == 0) {
            pthread_once(&g_trap_once, taut_wasm_install_fault_handlers);
            void *res = mmap(NULL, (size_t)TAUT_WASM_GUARD_RESERVE_BYTES, PROT_NONE,
                             MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
            if (res == MAP_FAILED) { free(ctx); return 0; }
            if (mem_bytes > 0) {
                if (mprotect(res, (size_t)mem_bytes, PROT_READ | PROT_WRITE) != 0) {
                    munmap(res, (size_t)TAUT_WASM_GUARD_RESERVE_BYTES);
                    free(ctx);
                    return 0;
                }
            }
            ctx->mem0_base = (uint8_t *)res;
            ctx->mem0_len = (uint64_t)mem_bytes;
            ctx->mem0_is_guarded = 1;
        } else if (mem_bytes > 0) {
            ctx->mem0_base = (uint8_t *)calloc(1, (size_t)mem_bytes);
            ctx->mem0_len = (uint64_t)mem_bytes;
            ctx->mem0_is_guarded = 0;
        }
    }
    if (num_globals > 0) {
        ctx->globals_ptr = (uint64_t *)calloc((size_t)(num_globals * 2), sizeof(uint64_t));
        ctx->globals_len = (uint64_t)num_globals;
    }
    if (need_gc) {
        if (!taut_wasm_gc_add_slab(ctx, TAUT_WASM_GC_SLAB_BYTES)) {
            free(ctx->globals_ptr);
            if (ctx->mem0_is_guarded) munmap(ctx->mem0_base, (size_t)TAUT_WASM_GUARD_RESERVE_BYTES);
            else free(ctx->mem0_base);
            free(ctx);
            return 0;
        }
    }
    ctx->gc_slow_fn = (uint64_t)(uintptr_t)&taut_wasm_gc_slow_alloc_helper;
    ctx->mem_grow_fn = (uint64_t)(uintptr_t)&taut_wasm_mem_grow_helper;
    ctx->mem_fill_fn = (uint64_t)(uintptr_t)&taut_wasm_mem_fill_helper;
    ctx->scratch_buf = (uint64_t *)calloc(256, sizeof(uint64_t));
    return (int64_t)(uintptr_t)ctx;
}

int64_t taut_wasm_ctx_new(int64_t mem_bytes, int64_t num_globals, int64_t gc_obj_cap, int64_t gc_word_cap) {
    (void)gc_word_cap;
    int64_t max_b = mem_bytes > 0 ? (int64_t)(4ULL * 1024ULL * 1024ULL * 1024ULL) : 0;
    return taut_wasm_ctx_new_ex(mem_bytes, max_b, 65536, num_globals, gc_obj_cap > 0 ? 1 : 0);
}

void taut_wasm_ctx_free(int64_t ctx_addr) {
    if (ctx_addr == 0) return;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx->mem0_base) {
        if (ctx->mem0_is_guarded) {
            munmap(ctx->mem0_base, (size_t)TAUT_WASM_GUARD_RESERVE_BYTES);
        } else {
            free(ctx->mem0_base);
        }
    }
    free(ctx->globals_ptr);
    gc_slab_node_t *cur = ctx->gc_slab_list;
    while (cur) {
        gc_slab_node_t *nxt = cur->next;
        free(cur->base);
        free(cur);
        cur = nxt;
    }
    free(ctx->scratch_buf);
    free(ctx);
}

void taut_wasm_ctx_write_mem(int64_t ctx_addr, int64_t off, const uint8_t *src, int64_t len) {
    if (ctx_addr == 0 || !src || len <= 0) return;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (off < 0 || (uint64_t)off + (uint64_t)len > ctx->mem0_len) return;
    memcpy(ctx->mem0_base + off, src, (size_t)len);
}

void taut_wasm_ctx_read_mem(int64_t ctx_addr, int64_t off, uint8_t *dst, int64_t len) {
    if (ctx_addr == 0 || !dst || len <= 0) return;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (off < 0 || (uint64_t)off + (uint64_t)len > ctx->mem0_len) return;
    memcpy(dst, ctx->mem0_base + off, (size_t)len);
}

uint32_t taut_wasm_ctx_load_u32(int64_t ctx_addr, int64_t off) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    uint32_t v = 0;
    if (ctx && off >= 0 && (uint64_t)off + 4u <= ctx->mem0_len) {
        memcpy(&v, ctx->mem0_base + off, 4);
    }
    return v;
}

void taut_wasm_ctx_store_u32(int64_t ctx_addr, int64_t off, uint32_t val) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && off >= 0 && (uint64_t)off + 4u <= ctx->mem0_len) {
        memcpy(ctx->mem0_base + off, &val, 4);
    }
}

void taut_wasm_ctx_set_global(int64_t ctx_addr, int64_t idx, uint64_t lo, uint64_t hi) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && idx >= 0 && (uint64_t)idx < ctx->globals_len) {
        ctx->globals_ptr[idx * 2] = lo;
        ctx->globals_ptr[idx * 2 + 1] = hi;
    }
}

uint64_t taut_wasm_ctx_get_global_lo(int64_t ctx_addr, int64_t idx) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && idx >= 0 && (uint64_t)idx < ctx->globals_len) {
        return ctx->globals_ptr[idx * 2];
    }
    return 0;
}

uint64_t taut_wasm_ctx_get_trap(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return ctx ? ctx->trap_code : 0;
}

void taut_wasm_ctx_clear_trap(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx) { ctx->trap_code = 0; ctx->trap_offset = 0; }
}

void taut_wasm_ctx_set_fuel(int64_t ctx_addr, int64_t fuel) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx) { ctx->fuel_remaining = fuel; }
}

int64_t taut_wasm_ctx_get_fuel(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return ctx ? ctx->fuel_remaining : 0;
}

// Allocate a direct bump-slab WasmGC object (header at +0 = (len<<32)|type_id, fields at +8..).
uint64_t taut_wasm_ctx_gc_alloc(int64_t ctx_addr, uint32_t tag, uint32_t type_id, const uint64_t *fields, int64_t count) {
    (void)tag;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || count < 0) return 0;
    uint64_t bytes = (uint64_t)(count + 1) * 8ull;
    uint64_t hdr = ((uint64_t)(uint32_t)count << 32) | (uint64_t)type_id;
    uint64_t obj = taut_wasm_gc_slow_alloc_helper(ctx, bytes, hdr);
    if (!obj) return 0;
    uint64_t *payload = (uint64_t *)(uintptr_t)(obj + 8ull);
    for (int64_t i = 0; i < count; i++) {
        payload[i] = fields ? fields[i] : 0;
    }
    return obj;
}

// Reset GC bump cursor to start of active slab between isolated benchmark runs (when desired).
void taut_wasm_ctx_gc_reset_if_single_slab(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && ctx->gc_slab_list && ctx->gc_slab_list->next == NULL) {
        ctx->gc_bump_ptr = ctx->gc_slab_list->base;
    }
}

// Host architecture & CLI argv probes.
int64_t taut_wasm_host_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 1;
#elif defined(__x86_64__) || defined(_M_X64)
    return 2;
#else
    return 0;
#endif
}

int64_t taut_wasm_arm64_has_lse(void) {
#if defined(__APPLE__) && defined(__aarch64__)
    int val = 0;
    size_t sz = sizeof(val);
    if (sysctlbyname("hw.optional.arm.FEAT_LSE", &val, &sz, NULL, 0) == 0 && val) return 1;
#endif
    return 0;
}

int64_t taut_wasm_host_argc(void) {
#if defined(__APPLE__)
    int *p = _NSGetArgc();
    return p ? (int64_t)(*p) : 0;
#else
    return 0;
#endif
}

int64_t taut_wasm_host_argv_len(int64_t idx) {
#if defined(__APPLE__)
    int *pc = _NSGetArgc();
    char ***pv = _NSGetArgv();
    if (!pc || !pv || idx < 0 || idx >= (int64_t)(*pc)) return 0;
    const char *s = (*pv)[idx];
    return s ? (int64_t)strlen(s) : 0;
#else
    (void)idx;
    return 0;
#endif
}

void taut_wasm_host_argv_copy(int64_t idx, uint8_t *dst, int64_t cap) {
#if defined(__APPLE__)
    int *pc = _NSGetArgc();
    char ***pv = _NSGetArgv();
    if (!pc || !pv || !dst || idx < 0 || idx >= (int64_t)(*pc) || cap <= 0) return;
    const char *s = (*pv)[idx];
    if (!s) return;
    size_t n = strlen(s);
    if (n > (size_t)cap) n = (size_t)cap;
    memcpy(dst, s, n);
#else
    (void)idx; (void)dst; (void)cap;
#endif
}
