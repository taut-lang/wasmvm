/*
 * wasmvm.h — Embeddable C-ABI Header for Taut WasmVM (WebAssembly 2.0/3.0 JIT + Interpreter)
 *
 * Build static library:
 *   taut build --lib static --backend kova --opt O3 vm -o libwasmvm.a
 *
 * Link from C / Rust (`cc` / `build.rs`):
 *   macOS: cc host.c libwasmvm.a -lm -lpthread -o host
 *   Linux: cc host.c libwasmvm.a -lm -lpthread -ldl -o host
 *
 * ABI v101 is 100% backwards-compatible with v100 and adds:
 *   - Typed multi-value calls (`wasmvm_func_call_*_vals`: i32/i64/f32/f64, 0..N params & results)
 *   - Exported linear memory access (`wasmvm_memory_size`, `wasmvm_memory_read`, `wasmvm_memory_write`)
 *   - Host function import linker (`wasmvm_linker_*`, `wasmvm_instance_new_with_linker`) across
 *     both Interpreter and Native JIT (Tier-1 / Tier-2) backends.
 *
 * All opaque handles (`wasmvm_engine_t*`, `wasmvm_module_t*`, `wasmvm_instance_t*`, `wasmvm_linker_t*`)
 * carry internal kind tags and generation counters: NULL, freed, or cross-kind handles fail closed
 * with `WASMVM_ERR_INVALID_HANDLE` (or `NULL` for constructors) instead of causing UB.
 */

#ifndef TAUT_WASMVM_H
#define TAUT_WASMVM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define WASMVM_ABI_VERSION 101

/* Execution tier modes passed to `wasmvm_engine_new(tier_mode)`. */
#define WASMVM_TIER_INTERPRETER (-1)
#define WASMVM_TIER_AUTO        0
#define WASMVM_TIER_1           1
#define WASMVM_TIER_2           2

/* Status codes returned by C-ABI calls (and negative error returns from `wasmvm_func_lookup`). */
typedef enum wasmvm_status_t {
    WASMVM_OK                    =  0,
    WASMVM_ERR_INVALID_ARG       = -1,
    WASMVM_ERR_INVALID_HANDLE    = -2,
    WASMVM_ERR_COMPILE           = -3,
    WASMVM_ERR_INSTANTIATE       = -4,
    WASMVM_ERR_NOT_FOUND         = -5,
    WASMVM_ERR_TRAP              = -6,
    WASMVM_ERR_TYPE_MISMATCH     = -7,
    WASMVM_ERR_OOM               = -8,
    WASMVM_ERR_OOB               = -9,
    WASMVM_ERR_BUFFER_TOO_SMALL  = -10
} wasmvm_status_t;

/*
 * Scalar value kind tags for `wasmvm_func_call_*_vals` and `wasmvm_linker_define_func`.
 * Bit encoding in `uint64_t` slots:
 *   - `WASMVM_VAL_I32`: lower 32 bits hold raw `uint32_t` bit pattern (zero-extended on output).
 *   - `WASMVM_VAL_I64`: all 64 bits hold raw `uint64_t` bit pattern.
 *   - `WASMVM_VAL_F32`: lower 32 bits hold IEEE-754 `float` bits (zero-extended on output).
 *   - `WASMVM_VAL_F64`: all 64 bits hold IEEE-754 `double` bits.
 */
typedef enum wasmvm_val_kind_t {
    WASMVM_VAL_I32 = 1,
    WASMVM_VAL_I64 = 2,
    WASMVM_VAL_F32 = 3,
    WASMVM_VAL_F64 = 4
} wasmvm_val_kind_t;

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
typedef struct wasmvm_linker   wasmvm_linker_t;

/*
 * Host function callback registered via `wasmvm_linker_define_func`.
 *
 * - `user_data`: opaque pointer supplied when defining the host function.
 * - `nparams` / `param_bits`: raw 64-bit bit patterns for the `nparams` arguments
 *   (`param_bits` is NULL when `nparams == 0`).
 * - `nresults` / `result_bits`: writable buffer for `nresults` raw 64-bit return bit patterns
 *   (`result_bits` is NULL when `nresults == 0`).
 *
 * Return `WASMVM_OK` (0) on success, or any non-zero value to trap WebAssembly execution
 * (returning a positive `wasmvm_trap_code_t` 1..25 records that trap code; negative codes
 * such as `WASMVM_ERR_TRAP` record `WASMVM_TRAP_UNREACHABLE`).
 */
typedef int32_t (*wasmvm_host_func_t)(
    void *user_data,
    int32_t nparams,
    const uint64_t *param_bits,
    int32_t nresults,
    uint64_t *result_bits
);

/* Library ABI & semantic version probes. */
int32_t wasmvm_abi_version(void);
int32_t taut_wasmvm_version_major(void);
int32_t taut_wasmvm_version_minor(void);

/* Engine lifecycle & tier probe. Returns NULL on failure; `wasmvm_engine_tier` returns
 * `WASMVM_TIER_*` (-1..2) or `WASMVM_ERR_INVALID_HANDLE` (-2) on invalid/freed handles. */
wasmvm_engine_t *wasmvm_engine_new(int32_t tier_mode);
int32_t wasmvm_engine_tier(wasmvm_engine_t *engine);
void wasmvm_engine_free(wasmvm_engine_t *engine);

/* Decode & validate a core WebAssembly module binary. Returns NULL on error (see `wasmvm_last_error`). */
wasmvm_module_t *wasmvm_module_compile(
    wasmvm_engine_t *engine,
    const uint8_t *wasm_ptr,
    size_t wasm_len
);
void wasmvm_module_free(wasmvm_module_t *module);

/* Host function import linker lifecycle & registration. */
wasmvm_linker_t *wasmvm_linker_new(wasmvm_engine_t *engine);
void wasmvm_linker_free(wasmvm_linker_t *linker);

int32_t wasmvm_linker_define_func(
    wasmvm_linker_t *linker,
    const char *module_name,
    const char *func_name,
    int32_t nparams,
    const uint8_t *param_kinds,
    int32_t nresults,
    const uint8_t *result_kinds,
    wasmvm_host_func_t callback_fn,
    void *user_data
);

/* JIT-compile / instantiate a validated module (executes `start` if present). Returns NULL on error/trap. */
wasmvm_instance_t *wasmvm_instance_new(wasmvm_module_t *module);
wasmvm_instance_t *wasmvm_instance_new_with_linker(
    wasmvm_module_t *module,
    wasmvm_linker_t *linker
);
void wasmvm_instance_free(wasmvm_instance_t *instance);

/* Export lookup: returns non-negative function index on success, or negative `wasmvm_status_t` on error. */
int32_t wasmvm_func_lookup(wasmvm_instance_t *instance, const char *export_name);

/*
 * Invoke an exported function with arbitrary mix of `i32`/`i64`/`f32`/`f64` params and results.
 * - If `argc == 0`, `arg_kinds` and `arg_bits` may be NULL.
 * - If the function has `nresults == 0`, `out_kinds` and `out_bits` may be NULL.
 * - If `nresults > max_results`, fails closed with `WASMVM_ERR_BUFFER_TOO_SMALL`
 *   (and writes the required `nresults` into `*out_nresults` if non-NULL).
 * - `out_kinds` and `out_nresults` are optional and may be NULL.
 */
int32_t wasmvm_func_call_idx_vals(
    wasmvm_instance_t *instance,
    int32_t func_idx,
    int32_t argc,
    const uint8_t *arg_kinds,
    const uint64_t *arg_bits,
    int32_t max_results,
    uint8_t *out_kinds,
    uint64_t *out_bits,
    int32_t *out_nresults
);
int32_t wasmvm_func_call_vals(
    wasmvm_instance_t *instance,
    const char *export_name,
    int32_t argc,
    const uint8_t *arg_kinds,
    const uint64_t *arg_bits,
    int32_t max_results,
    uint8_t *out_kinds,
    uint64_t *out_bits,
    int32_t *out_nresults
);

/* Bounds-checked, overflow-proof access to exported linear memory. */
int32_t wasmvm_memory_size(
    wasmvm_instance_t *instance,
    const char *export_name,
    size_t *out_bytes
);
int32_t wasmvm_memory_read(
    wasmvm_instance_t *instance,
    const char *export_name,
    uint32_t offset,
    uint8_t *dst,
    size_t len
);
int32_t wasmvm_memory_write(
    wasmvm_instance_t *instance,
    const char *export_name,
    uint32_t offset,
    const uint8_t *src,
    size_t len
);

/* Invoke an exported integer-typed (`i32`/`i64`) function by name or pre-resolved index (v100 compat). */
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

/* Invoke an exported floating-point (`f32`/`f64`) function by name or pre-resolved index (v100 compat). */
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
