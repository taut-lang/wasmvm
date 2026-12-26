// Minimal Audited C11 JIT Trap-Recovery, Fiber/Pinned-Reg Trampoline & Helper Kernel (TCB Boundary).
// All W^X mapping (`std.os.vmem`), networking (`std.os.net`), argv (`std.os.args`), `libkova` dlopen,
// and context lifecycle/memory/table/global accessors live in Pure Taut (`platform/native/*.taut`).

#define _GNU_SOURCE
#include <math.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#define TAUT_WASM_GUARD_RESERVE_BYTES (8ULL * 1024ULL * 1024ULL * 1024ULL)
#define TAUT_WASM_GC_SLAB_BYTES       (32u * 1024u * 1024u)
#define TAUT_WASM_JIT_STACK_BYTES     (2u * 1024u * 1024u)
typedef struct gc_slab_node { struct gc_slab_node *next; size_t bytes; uint8_t *base; } gc_slab_node_t;

// Fixed 8-byte aligned layout mirrored in `platform/native/ctx_ops.taut` and `compiler/codegen/`.
typedef struct taut_wasm_jit_ctx {
    uint8_t *mem0_base; uint64_t mem0_len; uint64_t *globals_ptr; uint64_t globals_len;
    uint8_t *gc_bump_ptr; uint8_t *gc_bump_end;
    uint64_t gc_slow_fn, mem_grow_fn, mem0_max_bytes, mem0_page_bytes, trap_code, trap_offset;
    int64_t fuel_remaining; uint64_t cancel_flag; uint64_t *scratch_buf;
    uint64_t waiter_count, mem_fill_fn; gc_slab_node_t *gc_slab_list; uint64_t mem0_is_guarded;
    uint64_t *vstack_base; uint64_t *table0_ptrs; uint32_t *table0_types;
    uint64_t table0_len, host_yield_fn, trap_yield_fn, mem_copy_fn, trunc_sat_fn, reserved_216;
    uint64_t pending_imp_idx, pending_nargs, pending_nrets; uint64_t *pending_vsp;
    uint64_t host_ret_val, host_has_ret, fiber_status; uint8_t *jit_stack;
    uint64_t host_regs[22], jit_regs[22], in_nested_call;
} taut_wasm_jit_ctx_t;

_Static_assert(offsetof(taut_wasm_jit_ctx_t, vstack_base) == 152, "vstack_base == 152");
_Static_assert(offsetof(taut_wasm_jit_ctx_t, pending_imp_idx) == 224, "pending_imp_idx == 224");
_Static_assert(offsetof(taut_wasm_jit_ctx_t, jit_stack) == 280, "jit_stack == 280");
_Static_assert(sizeof(taut_wasm_jit_ctx_t) == 648, "sizeof(taut_wasm_jit_ctx_t) == 648");

// --- Hardware Guard-Page & Stack-Overflow SIGSEGV/SIGBUS Trap Recovery ---
static _Thread_local sigjmp_buf g_wasm_trap_env;
static _Thread_local taut_wasm_jit_ctx_t *g_wasm_trap_ctx = NULL;
static _Thread_local uint8_t g_wasm_alt_stack[65536];
static _Thread_local int g_wasm_alt_ready = 0;
static pthread_once_t g_trap_once = PTHREAD_ONCE_INIT;
static struct sigaction g_prev_sigsegv, g_prev_sigbus;

static void taut_wasm_ensure_altstack(void) {
    if (g_wasm_alt_ready) return;
    stack_t ss = { .ss_sp = g_wasm_alt_stack, .ss_size = sizeof(g_wasm_alt_stack), .ss_flags = 0 };
    if (sigaltstack(&ss, NULL) == 0) g_wasm_alt_ready = 1;
}
static int taut_wasm_is_stack_fault(taut_wasm_jit_ctx_t *ctx, uintptr_t f) {
    if (ctx->jit_stack && f >= (uintptr_t)ctx->jit_stack && f < (uintptr_t)ctx->jit_stack + 65536u) return 1;
#if defined(__APPLE__)
    uintptr_t hi = (uintptr_t)pthread_get_stackaddr_np(pthread_self());
    size_t sz = pthread_get_stacksize_np(pthread_self());
    uintptr_t lo = (hi > sz) ? (hi - sz) : 0;
    return (lo > 262144u && f >= lo - 262144u && f < lo + 65536u);
#elif defined(__linux__)
    pthread_attr_t a; void *sb = NULL; size_t ss = 0;
    if (pthread_getattr_np(pthread_self(), &a) == 0) {
        pthread_attr_getstack(&a, &sb, &ss); pthread_attr_destroy(&a);
        uintptr_t lo = (uintptr_t)sb;
        return (lo > 262144u && f >= lo - 262144u && f < lo + 65536u);
    }
#endif
    return 0;
}
static void taut_wasm_fault_handler(int sig, siginfo_t *info, void *uc) {
    taut_wasm_jit_ctx_t *ctx = g_wasm_trap_ctx;
    if (ctx && info) {
        uintptr_t f = (uintptr_t)info->si_addr;
        if (ctx->mem0_is_guarded && ctx->mem0_base) {
            uintptr_t b = (uintptr_t)ctx->mem0_base;
            if (f >= b && f < b + (uintptr_t)TAUT_WASM_GUARD_RESERVE_BYTES) { ctx->trap_code = 5; siglongjmp(g_wasm_trap_env, 1); }
        }
        if (taut_wasm_is_stack_fault(ctx, f)) { ctx->trap_code = 10; siglongjmp(g_wasm_trap_env, 1); }
    }
    struct sigaction *prev = (sig == SIGBUS) ? &g_prev_sigbus : &g_prev_sigsegv;
    if ((prev->sa_flags & SA_SIGINFO) && prev->sa_sigaction) prev->sa_sigaction(sig, info, uc);
    else if (prev->sa_handler != SIG_DFL && prev->sa_handler != SIG_IGN) prev->sa_handler(sig);
    else { signal(sig, SIG_DFL); raise(sig); }
}
static void taut_wasm_install_fault_handlers(void) {
    struct sigaction sa; memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = taut_wasm_fault_handler; sa.sa_flags = SA_SIGINFO | SA_NODEFER | SA_ONSTACK;
    sigemptyset(&sa.sa_mask); sigaction(SIGSEGV, &sa, &g_prev_sigsegv); sigaction(SIGBUS, &sa, &g_prev_sigbus);
}

// --- JIT Slow-Path Runtime Callbacks (invoked directly by generated machine code) ---
static int taut_wasm_gc_add_slab(taut_wasm_jit_ctx_t *ctx, size_t min_bytes) {
    size_t sz = (min_bytes > TAUT_WASM_GC_SLAB_BYTES) ? ((min_bytes + 4095u) & ~(size_t)4095u) : TAUT_WASM_GC_SLAB_BYTES;
    uint8_t *raw = (uint8_t *)malloc(sz); if (!raw) return 0;
    gc_slab_node_t *n = (gc_slab_node_t *)malloc(sizeof(gc_slab_node_t));
    if (!n) { free(raw); return 0; }
    n->base = raw; n->bytes = sz; n->next = ctx->gc_slab_list;
    ctx->gc_slab_list = n; ctx->gc_bump_ptr = raw; ctx->gc_bump_end = raw + sz;
    return 1;
}
static uint64_t taut_wasm_gc_slow_alloc_helper(taut_wasm_jit_ctx_t *ctx, uint64_t bytes, uint64_t hdr) {
    if (!ctx || bytes < 8) return 0;
    if ((size_t)(ctx->gc_bump_end - ctx->gc_bump_ptr) < (size_t)bytes && !taut_wasm_gc_add_slab(ctx, (size_t)bytes)) { ctx->trap_code = 13; return 0; }
    uint8_t *p = ctx->gc_bump_ptr; ctx->gc_bump_ptr = p + bytes; *(uint64_t *)p = hdr;
    return (uint64_t)(uintptr_t)p;
}
static int64_t taut_wasm_mem_grow_helper(taut_wasm_jit_ctx_t *ctx, uint64_t delta_pages) {
    if (!ctx || ctx->mem0_page_bytes == 0) return -1;
    uint64_t old_pages = ctx->mem0_len / ctx->mem0_page_bytes;
    if (delta_pages == 0) return (int64_t)old_pages;
    if (delta_pages > 65536u) return -1;
    uint64_t add = delta_pages * ctx->mem0_page_bytes, nxt = ctx->mem0_len + add;
    if (nxt < ctx->mem0_len || nxt > ctx->mem0_max_bytes || !ctx->mem0_is_guarded || nxt > (4ULL << 30)) return -1;
    if (mprotect(ctx->mem0_base + ctx->mem0_len, (size_t)add, PROT_READ | PROT_WRITE) != 0) return -1;
    ctx->mem0_len = nxt; return (int64_t)old_pages;
}
static void taut_wasm_mem_fill_helper(taut_wasm_jit_ctx_t *ctx, uint64_t dst, uint64_t val, uint64_t len) {
    if (!ctx) return;
    uint64_t d = dst & 0xFFFFFFFFull, n = len & 0xFFFFFFFFull;
    if (d + n < d || d + n > ctx->mem0_len) { ctx->trap_code = 5; return; }
    if (n > 0) memset(ctx->mem0_base + d, (int)(val & 0xFFu), (size_t)n);
}
static void taut_wasm_mem_copy_helper(taut_wasm_jit_ctx_t *ctx, uint64_t dst, uint64_t src, uint64_t len) {
    if (!ctx) return;
    uint64_t d = dst & 0xFFFFFFFFull, s = src & 0xFFFFFFFFull, n = len & 0xFFFFFFFFull;
    if (d + n < d || d + n > ctx->mem0_len || s + n < s || s + n > ctx->mem0_len) { ctx->trap_code = 5; return; }
    if (n > 0) memmove(ctx->mem0_base + d, ctx->mem0_base + s, (size_t)n);
}

static uint64_t taut_wasm_trunc_sat_helper(taut_wasm_jit_ctx_t *ctx, uint64_t kind, uint64_t bits) {
    int trap = (kind >= 8u); uint64_t k = kind & 7u; double d = 0.0;
    if (k == 0u || k == 1u || k == 4u || k == 5u) { uint32_t b = (uint32_t)bits; float f; memcpy(&f, &b, 4); d = f; }
    else memcpy(&d, &bits, 8);
    if (isnan(d)) { if (trap && ctx) ctx->trap_code = 4; return 0; }
    if (k == 0u || k == 2u) {
        if (d <= -2147483649.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MIN; }
        if (d >= 2147483648.0)  { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MAX; }
        double t = trunc(d);
        if (t < -2147483648.0)  { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)(uint32_t)INT32_MIN; }
        return (uint64_t)(uint32_t)(int32_t)t;
    }
    if (k == 1u || k == 3u) {
        if (d <= -1.0)         { if (trap && ctx) ctx->trap_code = 3; return 0; }
        if (d >= 4294967296.0) { if (trap && ctx) ctx->trap_code = 3; return 0xFFFFFFFFull; }
        return (uint64_t)(uint32_t)trunc(d);
    }
    if (k == 4u || k == 6u) {
        if (d < -9223372036854775808.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)INT64_MIN; }
        if (d >= 9223372036854775808.0) { if (trap && ctx) ctx->trap_code = 3; return (uint64_t)INT64_MAX; }
        return (uint64_t)(int64_t)trunc(d);
    }
    if (d <= -1.0)                   { if (trap && ctx) ctx->trap_code = 3; return 0; }
    if (d >= 18446744073709551616.0) { if (trap && ctx) ctx->trap_code = 3; return UINT64_MAX; }
    return (uint64_t)trunc(d);
}

// --- Architecture-Specific Fiber & Pinned-Register Trampolines ---
#if defined(__aarch64__)
__attribute__((naked)) static void taut_a64_fiber_swap(uint64_t *save, uint64_t *load) {
    __asm__ volatile(
        "stp x19, x20, [x0, #0]\n   stp x21, x22, [x0, #16]\n  stp x23, x24, [x0, #32]\n"
        "stp x25, x26, [x0, #48]\n  stp x27, x28, [x0, #64]\n  stp x29, x30, [x0, #80]\n"
        "mov x9, sp\n               str x9, [x0, #96]\n        stp d8, d9, [x0, #104]\n"
        "stp d10, d11, [x0, #120]\n stp d12, d13, [x0, #136]\n stp d14, d15, [x0, #152]\n"
        "ldp x19, x20, [x1, #0]\n   ldp x21, x22, [x1, #16]\n  ldp x23, x24, [x1, #32]\n"
        "ldp x25, x26, [x1, #48]\n  ldp x27, x28, [x1, #64]\n  ldp x29, x30, [x1, #80]\n"
        "ldr x9, [x1, #96]\n        mov sp, x9\n               ldp d8, d9, [x1, #104]\n"
        "ldp d10, d11, [x1, #120]\n ldp d12, d13, [x1, #136]\n ldp d14, d15, [x1, #152]\n"
        "ret\n");
}
static void taut_wasm_fiber_done(taut_wasm_jit_ctx_t *ctx) {
    ctx->fiber_status = 0;
    taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
}
__attribute__((naked)) static void taut_a64_fiber_trampoline(void) {
    __asm__ volatile(
        "ldr x0, [x22, #0]\n  ldr x1, [x22, #8]\n  ldr x2, [x22, #16]\n  blr x23\n"
        "ldr x9, [x21, #152]\n str x0, [x9, #0]\n  mov x0, x21\n         br x24\n");
}
static uint64_t *taut_wasm_fiber_yield_host(
    taut_wasm_jit_ctx_t *ctx, uint64_t imp_idx, uint64_t nargs, uint64_t nrets, uint64_t *vsp
) {
    if (ctx && ctx->in_nested_call) { ctx->trap_code = 1; siglongjmp(g_wasm_trap_env, 1); }
    ctx->pending_imp_idx = imp_idx; ctx->pending_nargs = nargs; ctx->pending_nrets = nrets;
    ctx->pending_vsp = vsp; ctx->host_ret_val = 0; ctx->host_has_ret = 0; ctx->fiber_status = 1;
    taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
    uint64_t *nv = vsp - nargs;
    if (nrets > 0) { nv[0] = ctx->host_ret_val; nv += 1; }
    return nv;
}
static void taut_wasm_fiber_yield_trap(taut_wasm_jit_ctx_t *ctx, uint64_t tc) {
    if (!ctx) return;
    ctx->trap_code = tc;
    if (ctx->in_nested_call) siglongjmp(g_wasm_trap_env, 1);
    ctx->fiber_status = 2;
    taut_a64_fiber_swap(ctx->jit_regs, ctx->host_regs);
}
__attribute__((naked)) static uint64_t taut_a64_wasi_call_sync(
    uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, void *m0, taut_wasm_jit_ctx_t *ctx, const void *fn
) {
    __asm__ volatile(
        "stp x29, x30, [sp, #-48]!\n stp x19, x21, [sp, #16]\n stp x27, x28, [sp, #32]\n"
        "mov x19, x4\n mov x21, x5\n mov x27, x4\n mov x28, x5\n blr x6\n"
        "ldp x27, x28, [sp, #32]\n ldp x19, x21, [sp, #16]\n ldp x29, x30, [sp], #48\n ret\n");
}
__attribute__((naked)) static uint64_t taut_a64_call2_pinned(
    uint64_t a0, uint64_t a1, void *m0, taut_wasm_jit_ctx_t *ctx, const void *fn
) {
    __asm__ volatile(
        "stp x29, x30, [sp, #-32]!\n stp x27, x28, [sp, #16]\n"
        "mov x27, x2\n mov x28, x3\n blr x4\n"
        "ldp x27, x28, [sp, #16]\n ldp x29, x30, [sp], #32\n ret\n");
}
#else
static uint64_t *taut_wasm_fiber_yield_host(taut_wasm_jit_ctx_t *c, uint64_t i, uint64_t a, uint64_t r, uint64_t *v) {
    (void)c; (void)i; (void)a; (void)r; return v;
}
static void taut_wasm_fiber_yield_trap(taut_wasm_jit_ctx_t *c, uint64_t tc) {
    if (c) { c->trap_code = tc; if (c->in_nested_call) siglongjmp(g_wasm_trap_env, 1); }
}
#if defined(__x86_64__)
__attribute__((naked)) static uint64_t taut_x64_call2_pinned(
    uint64_t a0, uint64_t a1, void *m0, taut_wasm_jit_ctx_t *ctx, const void *fn
) {
    __asm__ volatile(
        "push %%r14\n push %%r15\n sub $8, %%rsp\n mov %%rdx, %%r14\n mov %%rcx, %%r15\n"
        "call *%%r8\n add $8, %%rsp\n pop %%r15\n pop %%r14\n ret\n" ::: "memory");
}
#endif
#endif

// --- Exported Minimal Entry Points (called from `platform/native/ctx_ops.taut` & `native.taut`) ---
int64_t taut_wasm_ctx_bind_helpers(void *ctx_addr, int64_t install_faults, int64_t need_gc) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx) return 0;
    (void)install_faults;
    pthread_once(&g_trap_once, taut_wasm_install_fault_handlers);
    if (need_gc && !taut_wasm_gc_add_slab(ctx, TAUT_WASM_GC_SLAB_BYTES)) return 0;
    ctx->gc_slow_fn    = (uint64_t)(uintptr_t)&taut_wasm_gc_slow_alloc_helper;
    ctx->mem_grow_fn   = (uint64_t)(uintptr_t)&taut_wasm_mem_grow_helper;
    ctx->mem_fill_fn   = (uint64_t)(uintptr_t)&taut_wasm_mem_fill_helper;
    ctx->host_yield_fn = (uint64_t)(uintptr_t)&taut_wasm_fiber_yield_host;
    ctx->trap_yield_fn = (uint64_t)(uintptr_t)&taut_wasm_fiber_yield_trap;
    ctx->mem_copy_fn   = (uint64_t)(uintptr_t)&taut_wasm_mem_copy_helper;
    ctx->trunc_sat_fn  = (uint64_t)(uintptr_t)&taut_wasm_trunc_sat_helper;
    return 1;
}
void taut_wasm_gc_free_slabs(void *ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx) return;
    for (gc_slab_node_t *c = ctx->gc_slab_list, *n; c; c = n) { n = c->next; free(c->base); free(c); }
    ctx->gc_slab_list = NULL;
}
typedef uint64_t (*taut_wasm_entry2_fn)(uint64_t, uint64_t, taut_wasm_jit_ctx_t *);
uint64_t taut_wasm_jit_call2(const void *fn_addr, uint64_t a0, uint64_t a1, void *ctx_addr) {
    taut_wasm_entry2_fn fn = (taut_wasm_entry2_fn)(uintptr_t)fn_addr;
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx) return fn(a0, a1, ctx);
    taut_wasm_ensure_altstack();
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx; g_wasm_trap_ctx = ctx;
    uint64_t r = (sigsetjmp(g_wasm_trap_env, 1) == 0) ? fn(a0, a1, ctx) : 0;
    g_wasm_trap_ctx = prev; return r;
}
uint64_t taut_wasm_jit_call2_pinned(const void *fn_addr, uint64_t a0, uint64_t a1, void *ctx_addr) {
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx || !fn_addr) return 0;
#if defined(__aarch64__) || defined(__x86_64__)
    taut_wasm_ensure_altstack();
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx; uint64_t pn = ctx->in_nested_call, r = 0;
    g_wasm_trap_ctx = ctx; ctx->in_nested_call = 1;
    if (sigsetjmp(g_wasm_trap_env, 1) == 0) {
#if defined(__aarch64__)
        r = taut_a64_call2_pinned(a0, a1, ctx->mem0_base, ctx, fn_addr);
#else
        r = taut_x64_call2_pinned(a0, a1, ctx->mem0_base, ctx, fn_addr);
#endif
    }
    ctx->in_nested_call = pn; g_wasm_trap_ctx = prev; return r;
#else
    (void)a0; (void)a1; return 0;
#endif
}

int64_t taut_wasm_wasi_start_args(void *ctx_addr, const void *entry, uint64_t a0, uint64_t a1, uint64_t a2, int64_t nargs) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx || !entry || nargs < 0 || nargs > 3 || !ctx->vstack_base || !ctx->jit_stack) return 2;
    taut_wasm_ensure_altstack();
    ctx->vstack_base[0] = (nargs >= 1) ? a0 : 0;
    ctx->vstack_base[1] = (nargs >= 2) ? a1 : 0;
    ctx->vstack_base[2] = (nargs >= 3) ? a2 : 0;
    memset(ctx->jit_regs, 0, sizeof(ctx->jit_regs));
    ctx->jit_regs[0] = ctx->jit_regs[8] = (uint64_t)(uintptr_t)ctx->mem0_base;
    ctx->jit_regs[2] = ctx->jit_regs[9] = (uint64_t)(uintptr_t)ctx;
    ctx->jit_regs[3] = (uint64_t)(uintptr_t)ctx->vstack_base;
    ctx->jit_regs[4] = (uint64_t)(uintptr_t)entry;
    ctx->jit_regs[5] = (uint64_t)(uintptr_t)&taut_wasm_fiber_done;
    ctx->jit_regs[11] = (uint64_t)(uintptr_t)&taut_a64_fiber_trampoline;
    ctx->jit_regs[12] = (uint64_t)(uintptr_t)(ctx->jit_stack + TAUT_WASM_JIT_STACK_BYTES - 16);
    ctx->trap_code = 0; ctx->fiber_status = 0; ctx->in_nested_call = 0;
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx; g_wasm_trap_ctx = ctx;
    if (sigsetjmp(g_wasm_trap_env, 1) == 0) {
        taut_a64_fiber_swap(ctx->host_regs, ctx->jit_regs);
        g_wasm_trap_ctx = prev; return (int64_t)ctx->fiber_status;
    }
    g_wasm_trap_ctx = prev; ctx->fiber_status = 2; return 2;
#else
    (void)ctx_addr; (void)entry; (void)a0; (void)a1; (void)a2; (void)nargs; return 2;
#endif
}

int64_t taut_wasm_wasi_resume(void *ctx_addr) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx) return 2;
    taut_wasm_ensure_altstack();
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx; g_wasm_trap_ctx = ctx;
    if (sigsetjmp(g_wasm_trap_env, 1) == 0) {
        taut_a64_fiber_swap(ctx->host_regs, ctx->jit_regs);
        g_wasm_trap_ctx = prev; return (int64_t)ctx->fiber_status;
    }
    g_wasm_trap_ctx = prev; ctx->fiber_status = 2; return 2;
#else
    (void)ctx_addr; return 2;
#endif
}

uint64_t taut_wasm_wasi_call_nested4(void *ctx_addr, const void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
#if defined(__aarch64__)
    taut_wasm_jit_ctx_t *ctx = (taut_wasm_jit_ctx_t *)ctx_addr;
    if (!ctx || !fn) return 0;
    taut_wasm_ensure_altstack();
    ctx->in_nested_call = 1;
    taut_wasm_jit_ctx_t *prev = g_wasm_trap_ctx; g_wasm_trap_ctx = ctx;
    uint64_t out = (sigsetjmp(g_wasm_trap_env, 1) == 0)
        ? taut_a64_wasi_call_sync(a0, a1, a2, a3, ctx->mem0_base, ctx, fn) : 0;
    g_wasm_trap_ctx = prev; ctx->in_nested_call = 0; return out;
#else
    (void)ctx_addr; (void)fn; (void)a0; (void)a1; (void)a2; (void)a3; return 0;
#endif
}
