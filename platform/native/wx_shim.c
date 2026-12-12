// Minimal Audited C11 W^X JIT Memory, 8GiB Virtual Guard-Page & Direct C-ABI Shim (TCB Boundary).
// Contains ZERO WebAssembly decoding, validation, compilation, or execution logic.
// All safety policies and linear typestate leases are enforced by Taut (`platform/native/native.taut`).

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <signal.h>
#include <poll.h>
#include <fcntl.h>
#include <errno.h>
#include <sys/socket.h>
#include <netinet/in.h>
#include <arpa/inet.h>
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
#define TAUT_WASM_JIT_STACK_BYTES     (2u * 1024u * 1024u)
#define TAUT_WASM_VSTACK_SLOTS        (65536u)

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
    // Extended Multi-Function WASI JIT + Symmetric Fiber Host Trampoline fields (offsets +152..):
    //   +152 (0x98): vstack_base
    //   +160 (0xA0): table0_ptrs
    //   +168 (0xA8): table0_types
    //   +176 (0xB0): table0_len
    //   +184 (0xB8): host_yield_fn
    //   +192 (0xC0): trap_yield_fn
    //   +200 (0xC8): mem_copy_fn
    //   +208 (0xD0): trunc_sat_fn
    //   +216 (0xD8): fminmax_fn
    uint64_t *vstack_base;
    uint64_t *table0_ptrs;
    uint32_t *table0_types;
    uint64_t table0_len;
    uint64_t host_yield_fn;
    uint64_t trap_yield_fn;
    uint64_t mem_copy_fn;
    uint64_t trunc_sat_fn;
    uint64_t fminmax_fn;
    uint64_t pending_imp_idx;
    uint64_t pending_nargs;
    uint64_t pending_nrets;
    uint64_t *pending_vsp;
    uint64_t host_ret_val;
    uint64_t host_has_ret;
    uint64_t fiber_status;
    uint8_t *jit_stack;
    uint64_t host_regs[22];
    uint64_t jit_regs[22];
    uint64_t in_nested_call;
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

// Native JIT `memory.copy(dst, src, len)` helper (overlap-safe via memmove).
static void taut_wasm_mem_copy_helper(taut_wasm_jit_ctx_t *ctx, uint64_t dst, uint64_t src, uint64_t len) {
    if (!ctx) return;
    uint64_t d = dst & 0xFFFFFFFFull;
    uint64_t s = src & 0xFFFFFFFFull;
    uint64_t n = len & 0xFFFFFFFFull;
    if (d + n < d || d + n > ctx->mem0_len || s + n < s || s + n > ctx->mem0_len) {
        ctx->trap_code = 5; // TrapCode.OutOfBoundsMemoryAccess
        return;
    }
    if (n > 0) {
        memmove(ctx->mem0_base + d, ctx->mem0_base + s, (size_t)n);
    }
}

// Exact WebAssembly float-to-int conversions (kind 0..7 = saturating; 8..15 = trapping):
//   0/8: i32_f32_s, 1/9: i32_f32_u, 2/10: i32_f64_s, 3/11: i32_f64_u,
//   4/12: i64_f32_s, 5/13: i64_f32_u, 6/14: i64_f64_s, 7/15: i64_f64_u.
static uint64_t taut_wasm_trunc_sat_helper(taut_wasm_jit_ctx_t *ctx, uint64_t kind, uint64_t bits) {
    int trap = (kind >= 8u);
    uint64_t k = kind & 7u;
    double d = 0.0;
    if (k == 0u || k == 1u || k == 4u || k == 5u) {
        uint32_t b32 = (uint32_t)bits;
        float f = 0.0f;
        memcpy(&f, &b32, 4);
        d = (double)f;
    } else {
        memcpy(&d, &bits, 8);
    }
    if (isnan(d)) {
        if (trap && ctx) ctx->trap_code = 4; // InvalidConversionToInteger
        return 0;
    }
    if (k == 0u || k == 2u) { // i32 signed: [-2147483648, 2147483647]
        if (d <= -2147483649.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MIN; }
        if (d >= 2147483648.0)  { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MAX; }
        double t = trunc(d);
        if (t < -2147483648.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MIN; }
        return (uint64_t)(uint32_t)(int32_t)t;
    }
    if (k == 1u || k == 3u) { // i32 unsigned: [0, 4294967295]
        if (d <= -1.0) { if (trap && ctx) ctx->trap_code = 3; return 0; }
        if (d >= 4294967296.0) { if (trap && ctx) ctx->trap_code = 3; return 0xFFFFFFFFull; }
        return (uint64_t)(uint32_t)trunc(d);
    }
    if (k == 4u || k == 6u) { // i64 signed: [-2^63, 2^63 - 1]
        if (d < -9223372036854775808.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)INT64_MIN; }
        if (d >= 9223372036854775808.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)INT64_MAX; }
        return (uint64_t)(int64_t)trunc(d);
    }
    // k == 5 || 7: i64 unsigned: [0, 2^64 - 1]
    if (d <= -1.0) { if (trap && ctx) ctx->trap_code = 3; return 0; }
    if (d >= 18446744073709551616.0) { if (trap && ctx) ctx->trap_code = 3; return UINT64_MAX; }
    return (uint64_t)trunc(d);
}

// Exact WebAssembly IEEE-754 min/max (kind: 0=f32.min, 1=f32.max, 2=f64.min, 3=f64.max).
static uint64_t taut_wasm_fminmax_helper(uint64_t kind, uint64_t a_bits, uint64_t b_bits) {
    if (kind <= 1u) {
        uint32_t au = (uint32_t)a_bits, bu = (uint32_t)b_bits;
        float a, b;
        memcpy(&a, &au, 4); memcpy(&b, &bu, 4);
        if (isnan(a) || isnan(b)) return 0x7FC00000ull;
        float r;
        if (a == 0.0f && b == 0.0f) {
            uint32_t out = (kind == 0u) ? (au | bu) : (au & bu);
            return (uint64_t)out;
        }
        r = (kind == 0u) ? ((a < b) ? a : b) : ((a > b) ? a : b);
        uint32_t ru; memcpy(&ru, &r, 4);
        return (uint64_t)ru;
    }
    double a, b;
    memcpy(&a, &a_bits, 8); memcpy(&b, &b_bits, 8);
    if (isnan(a) || isnan(b)) return 0x7FF8000000000000ull;
    if (a == 0.0 && b == 0.0) {
        return (kind == 2u) ? (a_bits | b_bits) : (a_bits & b_bits);
    }
    double r = (kind == 2u) ? ((a < b) ? a : b) : ((a > b) ? a : b);
    uint64_t ru; memcpy(&ru, &r, 8);
    return ru;
}

#if defined(__aarch64__)
__attribute__((naked))
static void taut_a64_fiber_swap(uint64_t *save, uint64_t *load) {
    __asm__ volatile(
        "stp x19, x20, [x0, #0]\n"
        "stp x21, x22, [x0, #16]\n"
        "stp x23, x24, [x0, #32]\n"
        "stp x25, x26, [x0, #48]\n"
        "stp x27, x28, [x0, #64]\n"
        "stp x29, x30, [x0, #80]\n"
        "mov x9, sp\n"
        "str x9, [x0, #96]\n"
        "stp d8, d9, [x0, #104]\n"
        "stp d10, d11, [x0, #120]\n"
        "stp d12, d13, [x0, #136]\n"
        "stp d14, d15, [x0, #152]\n"
        "ldp x19, x20, [x1, #0]\n"
        "ldp x21, x22, [x1, #16]\n"
        "ldp x23, x24, [x1, #32]\n"
        "ldp x25, x26, [x1, #48]\n"
        "ldp x27, x28, [x1, #64]\n"
        "ldp x29, x30, [x1, #80]\n"
        "ldr x9, [x1, #96]\n"
        "mov sp, x9\n"
        "ldp d8, d9, [x1, #104]\n"
        "ldp d10, d11, [x1, #120]\n"
        "ldp d12, d13, [x1, #136]\n"
        "ldp d14, d15, [x1, #152]\n"
        "ret\n"
    );
}

static void taut_wasm_fiber_done(taut_wasm_jit_ctx_t *ctx) {
    ctx->fiber_status = 0;
    taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
}

__attribute__((naked))
static void taut_a64_fiber_trampoline(void) {
    __asm__ volatile(
        "blr x23\n"
        "mov x0, x21\n"
        "br x24\n"
    );
}

static uint64_t *taut_wasm_fiber_yield_host(taut_wasm_jit_ctx_t *ctx, uint64_t imp_idx, uint64_t nargs, uint64_t nrets, uint64_t *vsp) {
    if (ctx && ctx->in_nested_call) {
        ctx->trap_code = 1;
        _longjmp(g_wasm_trap_env, 1);
    }
    ctx->pending_imp_idx = imp_idx;
    ctx->pending_nargs = nargs;
    ctx->pending_nrets = nrets;
    ctx->pending_vsp = vsp;
    ctx->host_ret_val = 0;
    ctx->host_has_ret = 0;
    ctx->fiber_status = 1;
    taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
    uint64_t *new_vsp = vsp - nargs;
    if (nrets > 0) {
        new_vsp[0] = ctx->host_ret_val;
        new_vsp += 1;
    }
    return new_vsp;
}

static void taut_wasm_fiber_yield_trap(taut_wasm_jit_ctx_t *ctx, uint64_t trap_code) {
    if (ctx) {
        ctx->trap_code = trap_code;
        if (ctx->in_nested_call) {
            _longjmp(g_wasm_trap_env, 1);
        }
        ctx->fiber_status = 2;
        taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
    }
}

__attribute__((naked))
static uint64_t taut_a64_wasi_call_sync(
    void *mem0_base, uint64_t *vsp_after_args, taut_wasm_jit_ctx_t *ctx,
    uint64_t *fp_at_args, int64_t fn_addr
) {
    __asm__ volatile(
        "stp x29, x30, [sp, #-48]!\n"
        "stp x19, x20, [sp, #16]\n"
        "stp x21, x22, [sp, #32]\n"
        "mov x19, x0\n"
        "mov x20, x1\n"
        "mov x21, x2\n"
        "mov x22, x3\n"
        "blr x4\n"
        "ldr x0, [x22]\n"
        "ldp x21, x22, [sp, #32]\n"
        "ldp x19, x20, [sp, #16]\n"
        "ldp x29, x30, [sp], #48\n"
        "ret\n"
    );
}
#else
static uint64_t *taut_wasm_fiber_yield_host(taut_wasm_jit_ctx_t *ctx, uint64_t imp_idx, uint64_t nargs, uint64_t nrets, uint64_t *vsp) {
    (void)ctx; (void)imp_idx; (void)nargs; (void)nrets; return vsp;
}
static void taut_wasm_fiber_yield_trap(taut_wasm_jit_ctx_t *ctx, uint64_t trap_code) {
    if (ctx) ctx->trap_code = trap_code;
}
#endif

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
    ctx->host_yield_fn = (uint64_t)(uintptr_t)&taut_wasm_fiber_yield_host;
    ctx->trap_yield_fn = (uint64_t)(uintptr_t)&taut_wasm_fiber_yield_trap;
    ctx->mem_copy_fn = (uint64_t)(uintptr_t)&taut_wasm_mem_copy_helper;
    ctx->trunc_sat_fn = (uint64_t)(uintptr_t)&taut_wasm_trunc_sat_helper;
    ctx->fminmax_fn = (uint64_t)(uintptr_t)&taut_wasm_fminmax_helper;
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
    free(ctx->vstack_base);
    free(ctx->table0_ptrs);
    free(ctx->table0_types);
    if (ctx->jit_stack) {
        munmap(ctx->jit_stack, TAUT_WASM_JIT_STACK_BYTES);
    }
    free(ctx);
}

// --- Multi-Function WASI Fiber Execution, Table 0 & Zero-Copy Native Memory Accessors ---

void taut_wasm_ctx_table0_init(int64_t ctx_addr, int64_t len) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || len <= 0) return;
    free(ctx->table0_ptrs);
    free(ctx->table0_types);
    ctx->table0_ptrs = (uint64_t *)calloc((size_t)len, sizeof(uint64_t));
    ctx->table0_types = (uint32_t *)calloc((size_t)len, sizeof(uint32_t));
    ctx->table0_len = (uint64_t)len;
}

void taut_wasm_ctx_table0_set(int64_t ctx_addr, int64_t idx, int64_t fn_addr, int64_t type_id) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || idx < 0 || (uint64_t)idx >= ctx->table0_len) return;
    ctx->table0_ptrs[idx] = (uint64_t)fn_addr;
    ctx->table0_types[idx] = (uint32_t)type_id;
}

int64_t taut_wasm_wasi_start_args(int64_t ctx_addr, int64_t entry_fn_addr, uint64_t a0, uint64_t a1, uint64_t a2, int64_t nargs) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || entry_fn_addr == 0 || nargs < 0 || nargs > 3) return 2;
    if (!ctx->vstack_base) {
        ctx->vstack_base = (uint64_t *)calloc(TAUT_WASM_VSTACK_SLOTS, sizeof(uint64_t));
        if (!ctx->vstack_base) return 2;
    }
    if (!ctx->jit_stack) {
        void *stk = mmap(NULL, TAUT_WASM_JIT_STACK_BYTES, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
        if (stk == MAP_FAILED) return 2;
        ctx->jit_stack = (uint8_t *)stk;
    }
    if (nargs >= 1) ctx->vstack_base[0] = a0;
    if (nargs >= 2) ctx->vstack_base[1] = a1;
    if (nargs >= 3) ctx->vstack_base[2] = a2;
    memset(ctx->jit_regs, 0, sizeof(ctx->jit_regs));
    ctx->jit_regs[0] = (uint64_t)(uintptr_t)ctx->mem0_base;             // x19
    ctx->jit_regs[1] = (uint64_t)(uintptr_t)(ctx->vstack_base + nargs); // x20 (vsp)
    ctx->jit_regs[2] = (uint64_t)(uintptr_t)ctx;                        // x21 (ctx)
    ctx->jit_regs[3] = (uint64_t)(uintptr_t)ctx->vstack_base;           // x22 (fp)
    ctx->jit_regs[4] = (uint64_t)(uintptr_t)entry_fn_addr;              // x23 (entry)
    ctx->jit_regs[5] = (uint64_t)(uintptr_t)&taut_wasm_fiber_done;      // x24 (done fn)
    ctx->jit_regs[11] = (uint64_t)(uintptr_t)&taut_a64_fiber_trampoline; // x30 (lr)
    ctx->jit_regs[12] = (uint64_t)(uintptr_t)(ctx->jit_stack + TAUT_WASM_JIT_STACK_BYTES - 16); // sp
    ctx->trap_code = 0;
    ctx->fiber_status = 0;
    ctx->in_nested_call = 0;

    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx;
    g_wasm_trap_ctx = ctx;
    if (_setjmp(g_wasm_trap_env) == 0) {
        taut_a64_fiber_swap(ctx->host_regs, ctx->jit_regs);
        g_wasm_trap_ctx = prev;
        return (int64_t)ctx->fiber_status;
    }
    g_wasm_trap_ctx = prev;
    ctx->fiber_status = 2;
    return 2;
#else
    (void)ctx_addr; (void)entry_fn_addr; (void)a0; (void)a1; (void)a2; (void)nargs;
    return 2;
#endif
}

int64_t taut_wasm_wasi_start(int64_t ctx_addr, int64_t entry_fn_addr) {
    return taut_wasm_wasi_start_args(ctx_addr, entry_fn_addr, 0, 0, 0, 0);
}

uint64_t taut_wasm_wasi_result(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return (ctx && ctx->vstack_base) ? ctx->vstack_base[0] : 0;
}

uint64_t taut_wasm_wasi_call_nested4(int64_t ctx_addr, int64_t fn_addr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || fn_addr == 0) return 0;
    if (!ctx->vstack_base) {
        ctx->vstack_base = (uint64_t *)calloc(TAUT_WASM_VSTACK_SLOTS, sizeof(uint64_t));
        if (!ctx->vstack_base) return 0;
    }
    uint64_t *nest = ctx->vstack_base + 16;
    if (ctx->pending_vsp && ctx->pending_vsp >= ctx->vstack_base &&
        ctx->pending_vsp + 1024 < ctx->vstack_base + TAUT_WASM_VSTACK_SLOTS) {
        nest = ctx->pending_vsp + 16;
    }
    nest[0] = a0;
    nest[1] = a1;
    nest[2] = a2;
    nest[3] = a3;
    ctx->in_nested_call = 1;
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx;
    g_wasm_trap_ctx = ctx;
    uint64_t out = 0;
    if (_setjmp(g_wasm_trap_env) == 0) {
        out = taut_a64_wasi_call_sync(ctx->mem0_base, nest + 4, ctx, nest, fn_addr);
    }
    g_wasm_trap_ctx = prev;
    ctx->in_nested_call = 0;
    return out;
#else
    (void)ctx_addr; (void)fn_addr; (void)a0; (void)a1; (void)a2; (void)a3;
    return 0;
#endif
}

int64_t taut_wasm_wasi_resume(int64_t ctx_addr) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx) return 2;
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx;
    g_wasm_trap_ctx = ctx;
    if (_setjmp(g_wasm_trap_env) == 0) {
        taut_a64_fiber_swap(ctx->host_regs, ctx->jit_regs);
        g_wasm_trap_ctx = prev;
        return (int64_t)ctx->fiber_status;
    }
    g_wasm_trap_ctx = prev;
    ctx->fiber_status = 2;
    return 2;
#else
    (void)ctx_addr;
    return 2;
#endif
}

int64_t taut_wasm_ctx_host_imp_idx(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return ctx ? (int64_t)ctx->pending_imp_idx : -1;
}

int64_t taut_wasm_ctx_host_nargs(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return ctx ? (int64_t)ctx->pending_nargs : 0;
}

uint64_t taut_wasm_ctx_host_arg(int64_t ctx_addr, int64_t idx) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || !ctx->pending_vsp || idx < 0 || (uint64_t)idx >= ctx->pending_nargs) return 0;
    return ctx->pending_vsp[idx - (int64_t)ctx->pending_nargs];
}

void taut_wasm_ctx_host_set_ret(int64_t ctx_addr, uint64_t val) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx) { ctx->host_ret_val = val; ctx->host_has_ret = 1; }
}

int64_t taut_wasm_ctx_mem_len(int64_t ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    return ctx ? (int64_t)ctx->mem0_len : 0;
}

uint8_t taut_wasm_ctx_load_u8(int64_t ctx_addr, int64_t off) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && off >= 0 && (uint64_t)off < ctx->mem0_len) return ctx->mem0_base[off];
    return 0;
}

uint16_t taut_wasm_ctx_load_u16(int64_t ctx_addr, int64_t off) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    uint16_t v = 0;
    if (ctx && off >= 0 && (uint64_t)off + 2u <= ctx->mem0_len) memcpy(&v, ctx->mem0_base + off, 2);
    return v;
}

uint64_t taut_wasm_ctx_load_u64(int64_t ctx_addr, int64_t off) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    uint64_t v = 0;
    if (ctx && off >= 0 && (uint64_t)off + 8u <= ctx->mem0_len) memcpy(&v, ctx->mem0_base + off, 8);
    return v;
}

void taut_wasm_ctx_store_u8(int64_t ctx_addr, int64_t off, uint8_t val) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && off >= 0 && (uint64_t)off < ctx->mem0_len) ctx->mem0_base[off] = val;
}

void taut_wasm_ctx_store_u16(int64_t ctx_addr, int64_t off, uint16_t val) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && off >= 0 && (uint64_t)off + 2u <= ctx->mem0_len) memcpy(ctx->mem0_base + off, &val, 2);
}

void taut_wasm_ctx_store_u64(int64_t ctx_addr, int64_t off, uint64_t val) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (ctx && off >= 0 && (uint64_t)off + 8u <= ctx->mem0_len) memcpy(ctx->mem0_base + off, &val, 8);
}

int64_t taut_wasm_ctx_grow_mem(int64_t ctx_addr, int64_t delta_pages) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || delta_pages < 0) return -1;
    return taut_wasm_mem_grow_helper(ctx, (uint64_t)delta_pages);
}

void taut_wasm_ctx_fill_mem(int64_t ctx_addr, int64_t dst, uint8_t val, int64_t len) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || dst < 0 || len <= 0 || (uint64_t)dst + (uint64_t)len > ctx->mem0_len) return;
    memset(ctx->mem0_base + dst, (int)val, (size_t)len);
}

void taut_wasm_ctx_copy_mem(int64_t ctx_addr, int64_t dst, int64_t src, int64_t len) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)(uintptr_t)ctx_addr;
    if (!ctx || dst < 0 || src < 0 || len <= 0) return;
    if ((uint64_t)dst + (uint64_t)len > ctx->mem0_len || (uint64_t)src + (uint64_t)len > ctx->mem0_len) return;
    memmove(ctx->mem0_base + dst, ctx->mem0_base + src, (size_t)len);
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

// Host architecture, POSIX poll & CLI argv probes.
void taut_wasm_ignore_sigpipe(void) {
#if defined(SIGPIPE)
    signal(SIGPIPE, SIG_IGN);
#endif
}

int64_t taut_wasm_poll_fd_readable(int64_t fd, int64_t timeout_ms) {
    if (fd < 0) return 1;
    struct pollfd pfd;
    pfd.fd = (int)fd;
    pfd.events = POLLIN | POLLHUP | POLLERR;
    pfd.revents = 0;
    int r = poll(&pfd, 1, (int)timeout_ms);
    return r > 0 ? 1 : 0;
}

// Non-blocking TCP connect with millisecond timeout.
// Returns >= 0 (connected blocking fd), -2 on timeout, -1 on other error.
int64_t taut_wasm_tcp_connect_timeout(const uint8_t *ip_ptr, int64_t ip_len, int64_t port, int64_t timeout_ms) {
    if (!ip_ptr || ip_len <= 0 || ip_len >= 63 || port <= 0 || port > 65535) return -1;
    char ip[64];
    memcpy(ip, ip_ptr, (size_t)ip_len);
    ip[ip_len] = '\0';

    struct sockaddr_storage ss;
    socklen_t slen = 0;
    int af = AF_INET;
    memset(&ss, 0, sizeof(ss));
    struct sockaddr_in *sa4 = (struct sockaddr_in *)&ss;
    if (inet_pton(AF_INET, ip, &sa4->sin_addr) == 1) {
        sa4->sin_family = AF_INET;
        sa4->sin_port = htons((uint16_t)port);
        slen = sizeof(struct sockaddr_in);
        af = AF_INET;
    } else {
        struct sockaddr_in6 *sa6 = (struct sockaddr_in6 *)&ss;
        if (inet_pton(AF_INET6, ip, &sa6->sin6_addr) != 1) return -1;
        sa6->sin6_family = AF_INET6;
        sa6->sin6_port = htons((uint16_t)port);
        slen = sizeof(struct sockaddr_in6);
        af = AF_INET6;
    }

    int fd = socket(af, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0 && timeout_ms >= 0) {
        fcntl(fd, F_SETFL, flags | O_NONBLOCK);
    }
    int r = connect(fd, (struct sockaddr *)&ss, slen);
    if (r == 0) {
        if (flags >= 0 && timeout_ms >= 0) fcntl(fd, F_SETFL, flags);
        return (int64_t)fd;
    }
    if (errno == EINPROGRESS && timeout_ms >= 0) {
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = POLLOUT;
        pfd.revents = 0;
        int pr = poll(&pfd, 1, (int)timeout_ms);
        if (pr == 0) {
            close(fd);
            return -2;
        }
        if (pr < 0) {
            close(fd);
            return -1;
        }
        int so_err = 0;
        socklen_t elen = sizeof(so_err);
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &elen) < 0) {
            close(fd);
            return -1;
        }
        if (so_err != 0) {
            close(fd);
            return so_err == ETIMEDOUT ? -2 : -1;
        }
        if (flags >= 0) fcntl(fd, F_SETFL, flags);
        return (int64_t)fd;
    }
    int saved = errno;
    close(fd);
    return saved == ETIMEDOUT ? -2 : -1;
}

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
