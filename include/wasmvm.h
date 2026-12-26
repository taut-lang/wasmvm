/*
 * wasmvm.h — Embeddable C-ABI Header for Taut WasmVM (WebAssembly 2.0/3.0 JIT + Interpreter)
 *
 * Build static library:
 *   taut build --lib static --backend kova --opt O3 vm -o libwasmvm.a
 *
 * Link from C / Rust (`cc` / `build.rs`):
 *   cc host.c libwasmvm.a -lm -lpthread -ldl -o host
 *
 * All opaque handles (`wasmvm_engine_t*`, `wasmvm_module_t*`, `wasmvm_instance_t*`) carry
 * internal kind tags and generation counters: NULL, freed, or cross-kind handles fail closed
 * with `WASMVM_ERR_INVALID_HANDLE` instead of causing UB.
 */

#ifndef TAUT_WASMVM_H
#define TAUT_WASMVM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define WASMVM_ABI_VERSION 100

/* Execution tier modes passed to `wasmvm_engine_new(tier_mode)`. */
#define WASMVM_TIER_INTERPRETER (-1)
#define WASMVM_TIER_AUTO        0
#define WASMVM_TIER_1           1
#define WASMVM_TIER_2           2

/* Status codes returned by `wasmvm_func_call_*` and negative error returns from `wasmvm_func_lookup`. */
typedef enum wasmvm_status_t {
    WASMVM_OK                    =  0,
    WASMVM_ERR_INVALID_ARG       = -1,
    WASMVM_ERR_INVALID_HANDLE    = -2,
    WASMVM_ERR_COMPILE           = -3,
    WASMVM_ERR_INSTANTIATE       = -4,
    WASMVM_ERR_NOT_FOUND         = -5,
    WASMVM_ERR_TRAP              = -6,
    WASMVM_ERR_TYPE_MISMATCH     = -7,
    WASMVM_ERR_OOM               = -8
} wasmvm_status_t;

/* WebAssembly trap codes returned by `wasmvm_last_trap_code()` (mirrors `wasm/errors.taut`). */
typedef enum wasmvm_trap_code_t {
    WASMVM_TRAP_NONE                         =  0,
    WASMVM_TRAP_UNREACHABLE                  =  1,
    WASMVM_TRAP_INT_DIV_BY_ZERO              =  2,
    WASMVM_TRAP_INT_OVERFLOW                 =  3,
    WASMVM_TRAP_INVALID_CONV_TO_INT          =  4,
    WASMVM_TRAP_OOB_MEMORY                   =  5,
    WASMVM_TRAP_OOB_TABLE                    =  6,
    WASMVM_TRAP_INDIRECT_CALL_TYPE_MISMATCH  =  7,
    WASMVM_TRAP_UNDEFINED_ELEMENT            =  8,
    WASMVM_TRAP_UNINITIALIZED_ELEMENT        =  9,
    WASMVM_TRAP_CALL_STACK_EXHAUSTED         = 10,
    WASMVM_TRAP_NULL_REFERENCE               = 11,
    WASMVM_TRAP_NULL_FUNCREF                 = 12,
    WASMVM_TRAP_CAST_FAILURE                 = 17,
    WASMVM_TRAP_OOB_ARRAY                    = 18,
    WASMVM_TRAP_FUEL_EXHAUSTED               = 23,
    WASMVM_TRAP_RESOURCE_LIMIT               = 25
} wasmvm_trap_code_t;

/* Opaque, generation-checked handles. */
typedef struct wasmvm_engine   wasmvm_engine_t;
typedef struct wasmvm_module   wasmvm_module_t;
typedef struct wasmvm_instance wasmvm_instance_t;

/* Library ABI & semantic version probes. */
int32_t wasmvm_abi_version(void);
int32_t taut_wasmvm_version_major(void);
int32_t taut_wasmvm_version_minor(void);

/* Engine lifecycle. Returns NULL on failure. */
wasmvm_engine_t *wasmvm_engine_new(int32_t tier_mode);
void wasmvm_engine_free(wasmvm_engine_t *engine);

/* Decode & validate a core WebAssembly module binary. Returns NULL on error (see `wasmvm_last_error`). */
wasmvm_module_t *wasmvm_module_compile(
    wasmvm_engine_t *engine,
    const uint8_t *wasm_ptr,
    size_t wasm_len
);
void wasmvm_module_free(wasmvm_module_t *module);

/* JIT-compile / instantiate a validated module (executes `start` if present). Returns NULL on error/trap. */
wasmvm_instance_t *wasmvm_instance_new(wasmvm_module_t *module);
void wasmvm_instance_free(wasmvm_instance_t *instance);

/* Export lookup: returns non-negative function index on success, or negative `wasmvm_status_t` on error. */
int32_t wasmvm_func_lookup(wasmvm_instance_t *instance, const char *export_name);

/* Invoke an exported integer-typed (`i32`/`i64`) function by name or pre-resolved index. */
int32_t wasmvm_func_call_i64(
    wasmvm_instance_t *instance,
    const char *export_name,
    int32_t argc,
    const int64_t *args,
    int64_t *out_res
);
int32_t wasmvm_func_call_idx_i64(
    wasmvm_instance_t *instance,
    int32_t func_idx,
    int32_t argc,
    const int64_t *args,
    int64_t *out_res
);

/* Invoke an exported floating-point (`f32`/`f64`) function by name or pre-resolved index. */
int32_t wasmvm_func_call_f64(
    wasmvm_instance_t *instance,
    const char *export_name,
    int32_t argc,
    const double *args,
    double *out_res
);
int32_t wasmvm_func_call_idx_f64(
    wasmvm_instance_t *instance,
    int32_t func_idx,
    int32_t argc,
    const double *args,
    double *out_res
);

/* Thread-local diagnostic getters for the most recent failed call on the current thread. */
int32_t wasmvm_last_trap_code(void);
const char *wasmvm_last_error(void);

#ifdef __cplusplus
}
#endif

#endif /* TAUT_WASMVM_H */
