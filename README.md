# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, verified ARM64 & AMD64 JIT compilers, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live in the exact same window on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all 4 runtimes:

| Dimension | `taut-lang/wasmvm` (Kova `-O3`) | `taut-lang/wasmvm` (LLVM `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Official Wasm Spec (12 suites)** | **12/12 · 100.00%** (`82,374/82,374`) | **12/12 · 100.00%** (`82,374/82,374`) | reference | reference | **`404/404` scripts · 0 failures on both backends** |
| **Native ARM64 JIT (22 workloads)** | **16/22 · `1.52x` vs Go** (`1.46x` LLGo) | **18/22 · `1.58x` vs Go** (`1.52x` LLGo) | baseline | baseline | **`call-control` `11.79 ns` (`10.25x`/`16.05x`) · `sha256-clang` `179.3–182.1 ns`** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · `4.25x` vs Go** (`5.77x` LLGo · **`1.14x` vs LLVM**) | **22/22 clean sweep · `3.73x` vs Go** (`5.07x` LLGo) | baseline | baseline | **Kova `-O3` beats LLVM `-O3` on 19/22 workloads (`0.878x` geomean)** |
| **Native JIT Compile Time (median)** | **86.9 µs** (`2.96x` vs Go · `3.03x` vs LLGo) | **107.1 µs** (`2.58x` vs Go · `2.64x` vs LLGo) | 254.0 µs | 253.4 µs | **`2.6x–3.0x` faster JIT compilation** |
| **WASI P1 Native ARM64 JIT** | **72/72 (`7.50s`, `6.6 MB`)** · Go guest **`0.252s`** | **72/72 (`7.50s`, `4.4 MB`)** · Go guest **`0.330s`** | baseline | baseline | **Multi-fn WASI JIT + zero-copy `mem0` (`0.642s` Kova / `1.579s` LLVM interp)** |
| **WASI Preview 2 / 3 Components** | **147 / 155** upstream Wasmtime PASS (`34.5s`) | **147 / 155** upstream Wasmtime PASS (`41.5s`, `61.9 MB`) | reference | reference | **100% of all 147 CLI-runnable components on BOTH backends (P2 & P3 async)** |
| **CLI Native Binary Size** | **2.00 MiB** (`2,097,312 B`) | **2.90 MiB** (`3,037,208 B`) | 16.03 MiB | 5.55 MiB (bench subset) | **`8.0x` (Kova) – `5.5x` (LLVM) smaller than Go CLI** |
| **Non-Test Codebase Size** | **33,624 LOC** (37 files: 35 Taut + 2 C) | same source | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **`2.63x` fewer non-test LOC · `1,355` LOC audited C11 TCB** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC) | **Zero-GC** (Perceus RC, `live=0`) | Go tracing GC | Boehm / Go GC | **0 host GC pauses · 0 leaks across all 11 packages (`23/23` tests)** |
| **Machine-Checked Formal Proofs** | **13,491** (same verified HIR) | **13,491** (`13,211` L0Fast + `280` Z3) | 0 | 0 | **0 diagnostics · 0 taint · SHA-256 sealed receipt** |
| **Protocol Model Checks** | **8/8 PASS** (4 safety + 4 fault) | same | 0 | 0 | **Exhaustive W^X, GC safepoint, atomic wait, async stream** |
| **Verification Receipt** | **SHA-256 sealed** | same | N/A | N/A | [`docs/verification.receipt.json`](docs/verification.receipt.json) |

---

## Why Taut? (Compile-Time Security & Systems Advantages)

1. **`linear record` Security State Machines (Zero-Overhead Compile-Time Enforcement)**:
   - `UnvalidatedModule -> validate_module -> ValidatedModule`: the execution engines and JIT accept *only* `ValidatedModule`; skipping WebAssembly validation is a compile-time error (`E0821`).
   - `WritableCodeBuf -> seal_and_publish -> PublishedCode`: W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`) code buffers cannot be executed while writable, cannot be written after sealing, and cannot be leaked without explicit destruction.
   - `NativeInstance` & `RootScope`: linear resource lifecycles enforce balanced cleanup and GC safepoint discipline statically.
2. **100% L0Fast-Verified ARM64 & Complete AMD64 (`x86_64`) JIT Compilers**:
   - Every ARM64 / NEON / LSE atomic encoder in [`compiler/codegen/arm64_enc.taut`](compiler/codegen/arm64_enc.taut) uses `pack_bits[UInt32]` with refinement-typed operands (`Reg`, `Imm12`, `Imm19`, `Imm26`, `Shift2`, `Shift6`, `Lane4`) and `ensures` bit-slice postconditions proved automatically in L0Fast.
   - Multi-function ARM64 WASI JIT in [`compiler/codegen/arm64_wasi_jit.taut`](compiler/codegen/arm64_wasi_jit.taut) compiles entire multi-thousand-function WASI modules (`call`, `call_indirect`, `return_call`, `memory.grow`, `memory.copy/fill`, bulk memory, 64-bit arithmetic, floats) into native ARM64 code with a symmetric C11 fiber host-import trampoline (`wx_shim.c`), running a real 1,948-function Go WASI guest (`go-guest.wasm`) in **`0.252s`** (Kova `-O3`) / **`0.330s`** (LLVM `-O3`), alongside a zero-copy `mem0` interpreter at **`0.642s`** (Kova `-O3`) / **`1.579s`** (LLVM `-O3`).
   - Complete verified x86-64 (AMD64) instruction encoder & SysV ABI JIT in [`compiler/codegen/amd64_enc.taut`](compiler/codegen/amd64_enc.taut), [`compiler/codegen/amd64_jit.taut`](compiler/codegen/amd64_jit.taut), and [`compiler/codegen/amd64_jit_test.taut`](compiler/codegen/amd64_jit_test.taut) covering integer/FP/SIMD/memory/GC/atomics/calls/fuel metering.
3. **Executable Protocol Model Checking (`taut modelcheck protocols/protocols.taut`)**:
   - 4 formal safety proofs + 4 fault-injected negative controls verifying: W^X code-lease retirement (no UAF), native GC safepoint discipline, atomic wait/notify lost-wakeup freedom, and bounded async byte-stream backpressure.
4. **Minimal Audited C11 TCB (Only 2 Self-Contained Shims, 1,355 LOC total)**:
   - [`platform/native/wx_shim.c`](platform/native/wx_shim.c) (`886 LOC`): `MAP_JIT` W^X sealing, 8 GiB `PROT_NONE` guarded Wasm32 linear memory with `SIGSEGV`/`SIGBUS` trap recovery, bump-pointer WasmGC slab refill, and symmetric ARM64 host-import fiber trampoline for multi-function native WASI JIT.
   - [`engine/memory/shared_mem.c`](engine/memory/shared_mem.c) (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
   - **100% Pure-Taut WASI Capability VFS & Networking**: WASI Preview 1 (`wasi/preview1/preview1.taut`), Preview 2/3 FS & HTTP/1.1 client (`wasi/preview23/fs_http_sockets.taut`), and Preview 2/3 TCP/UDP/DNS sockets (`wasi/preview23/sockets.taut`) are implemented purely in Taut on `std.os.fs` and `std.os.net` — zero C VFS or socket shims.

---

## Feature Parity Matrix (`cpunion/wasmvm` Alignment)

| Area | Implemented Scope |
|---|---|
| **Core Profiles** | WebAssembly Core 2.0 (`core2`) + Core 3.0 (`core3`: GC, Exception Handling, Typed Function References, Tail Calls, Memory64, Multi-Memory, Extended Constant Expressions, Relaxed SIMD, Reference Types, Bulk Memory, Fixed-Width SIMD, Multi-Value, Sign Extension, Non-Trapping Float-to-Int) |
| **Phase 3–4 Extensions** | `Threads` (shared memory, LSE atomics, real POSIX futex/condvar `memory.atomic.wait32/64` & `notify`), `Compact Import Section` (`0x7E`/`0x7F`), `Wide Arithmetic`, `Custom Page Sizes`, `Custom Descriptors` (`0x4C`/`0x4D`), `Stack Switching` (`cont.new`/`bind`/`suspend`/`resume`/`switch`) |
| **Execution Engines** | 3-Address Register-Slot Superinstruction Interpreter with precise Cheney copying compacting GC (`engine/execute/reg_interp.taut` + full Core 3.0 fallback `interp.taut`), Verified Native ARM64 JIT (`arm64_jit.taut` + multi-fn WASI JIT `arm64_wasi_jit.taut`) with optional `--fuel N` metering, and Complete Verified AMD64 JIT (`amd64_jit.taut`) |
| **Component Model** | End-to-end Component Model binary decoder + nested/composed component flattening + Canonical ABI executor (`component/component.taut`, `wasi/preview23/runner.taut`): `cabi_realloc`, resource liveness & child-borrow tracking, async task callbacks (`[async-lift]` / `[async-lower]` / `[callback]` / `[task-return]`), streams, futures, waitable sets, and WASI P1 adapter bridge |
| **WASI** | **Preview 1** (`72/72` official suite native ARM64 JIT on both LLVM `-O3` & Kova `-O3` + Go WASI guest, all 46 imports, 100% pure-Taut capability `*at` POSIX VFS), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (**`147/155`** upstream Wasmtime components passing on BOTH Kova `-O3` & LLVM `-O3` — 100% of all 147 CLI-runnable non-mock components: CLI, P2/P3 async FS, capability sandbox security, HTTP RFC-9110 types & async-deferred outbound HTTP/1.1 client, `--allow-net`/`--deny-listen` TCP/UDP/DNS sockets & busy-poll readiness, P3 async clocks, random, WASI P1 bridge, composed middleware) |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `bench`, `bench-p3`, `spectest`) with automatic Component binary detection and `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--allow-net`, `--deny-listen`, `--cwd`, `--forbidden-header`, `--argv0`, `--no-args`, `--max-handles`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--max-threads`, `--fuel`, `--timeout`, `--native-code-bytes` |

---

## Official Spec & Guest Conformance

Measured directly via `./bin/wasmvm spectest` and `./bin/wasmvm run` against the pinned official WebAssembly specification test suites and upstream WASI / Component Model fixtures — **100% assertion-for-assertion identical on both `--backend llvm --opt O3` AND `--backend kova --opt O3`**:

| Suite | Passed / Total (LLVM & Kova) | Pass Rate | Notes |
|---|---:|---:|---|
| **WebAssembly Core 3.0** (`259 scripts`) | **64,025 / 64,025** | **100.00%** | **259/259 scripts 100%, 0 failures (LLVM `-O3` & Kova `-O3`)** |
| **`memory64`** (`21 scripts`) | **13,525 / 13,525** | **100.00%** | 21/21 scripts 100% |
| **`function-references`** (`19 scripts`) | **1,130 / 1,130** | **100.00%** | `--profile core2 --function-references --tail-call` (19/19 100%) |
| **`gc`** (`23 scripts`) | **944 / 944** | **100.00%** | 23/23 scripts 100% |
| **`multi-memory`** (`39 scripts`) | **816 / 816** | **100.00%** | 39/39 scripts 100% |
| **`threads`** (`17 scripts`) | **814 / 814** | **100.00%** | `--profile core2 --threads` (17/17 100%) |
| **`exception-handling`** (`9 scripts`) | **452 / 452** | **100.00%** | 9/9 scripts 100% |
| **`extended-const`** (`3 scripts`) | **284 / 284** | **100.00%** | `--profile core2 --extended-const` (3/3 100%) |
| **`wide-arithmetic`** (`1 script`) | **109 / 109** | **100.00%** | `--wide-arithmetic` (1/1 100%) |
| **`tail-call`** (`2 scripts`) | **108 / 108** | **100.00%** | 2/2 scripts 100% |
| **`relaxed-simd`** (`7 scripts`) | **93 / 93** | **100.00%** | `--relaxed-simd` (7/7 100%) |
| **`custom-page-sizes`** (`4 scripts`) | **74 / 74** | **100.00%** | `--custom-page-sizes` (4/4 100%) |
| **Total Across All 12 Official Wasm Spec Suites** | **82,374 / 82,374** | **100.00%** | **12 / 12 official suites (`404 / 404` scripts) at 100.00% on BOTH backends** |
| **Official WASI Preview 1 Native ARM64 JIT** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (`7.50s` / `4.4 MB` LLVM · `7.50s` / `6.6 MB` Kova) |
| **Real Go WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 1,948 funcs (2.93 MB): **`0.252s`** native / **`0.642s`** interp (Kova) · **`0.330s`** native / **`1.579s`** interp (LLVM) |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation (`3.7 MB` LLVM · `5.9 MB` Kova) |
| **Upstream WASI Preview 2 / Preview 3 Components** | **147 / 155 PASS** | **94.8%** | **100% of all 147 CLI-runnable non-mock components on BOTH Kova `-O3` (`34.5s`) & LLVM `-O3` (`41.5s`, `61.9 MB` peak)** |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live same-window 4-way run on Apple M4 Max (identical `.wasm` binaries, 5 warmups + 9 samples median, exact `u32` parity):

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | LLVM vs Go / LLGo |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | **11.792** | 21.292 | 120.858 | 189.217 | **10.25x / 16.05x** | **5.68x / 8.89x** |
| `core/integer-mix` | 1.506 | 1.506 | 1.522 | **1.469** | **1.01x** / 0.98x | **1.01x** / 0.98x |
| `core/function-calls` | **0.759** | 0.760 | 0.762 | 0.769 | **1.00x / 1.01x** | **1.00x / 1.01x** |
| `core/memory-load-store` | 0.402 | **0.396** | 0.400 | 0.403 | 1.00x / **1.00x** | **1.01x / 1.02x** |
| `memory/narrow-unaligned` | 0.591 | **0.579** | 0.631 | 0.643 | **1.07x / 1.09x** | **1.09x / 1.11x** |
| `memory/dependent-address` | 1.392 | **1.381** | 1.523 | 1.489 | **1.09x / 1.07x** | **1.10x / 1.08x** |
| `memory/float64-unaligned` | **0.672** | 0.684 | 0.709 | 0.703 | **1.05x / 1.05x** | **1.04x / 1.03x** |
| `runtime/simd-memory-full` | 1.035 | **1.024** | 3.292 | 3.080 | **3.18x / 2.98x** | **3.21x / 3.01x** |
| `runtime/simd-memory-widen` | **1.013** | **1.013** | 1.014 | 1.079 | **1.00x / 1.06x** | **1.00x / 1.06x** |
| `runtime/simd-memory-lanes` | **2.037** | 2.041 | 4.910 | 4.811 | **2.41x / 2.36x** | **2.41x / 2.36x** |
| `gc/i31-roundtrip` | 1.282 | **1.262** | 1.316 | 1.357 | **1.03x / 1.06x** | **1.04x / 1.08x** |
| `gc/struct-access` | 1.023 | **1.019** | 1.020 | 1.020 | 1.00x / 1.00x | **1.00x / 1.00x** |
| `gc/struct-allocation` | **3.658** | 3.919 | 15.757 | 19.118 | **4.31x / 5.23x** | **4.02x / 4.88x** |
| `gc/struct-indirect-access` | 1.526 | 1.516 | 1.465 | **1.460** | 0.96x / 0.96x | 0.97x / 0.96x |
| `threads/private-memory` | 0.253 | 0.254 | 0.254 | **0.244** | **1.00x** / 0.96x | 1.00x / 0.96x |
| `threads/shared-memory` | 1.008 | **0.253** | 1.001 | 0.254 | 0.99x / 0.25x | **3.96x / 1.00x** |
| `threads/atomic-rmw` | 1.786 | 1.771 | 1.754 | **1.678** | 0.98x / 0.94x | 0.99x / 0.95x |
| `threads/notify-empty` | **0.250** | 0.253 | 0.766 | 0.772 | **3.06x / 3.08x** | **3.03x / 3.05x** |
| `threads/wait-mismatch` | **0.268** | **0.268** | 0.770 | 0.771 | **2.88x / 2.88x** | **2.88x / 2.88x** |
| `threads/wait-timeout` | 0.277 | **0.272** | 0.765 | 0.754 | **2.76x / 2.72x** | **2.81x / 2.77x** |
| `apps/sha256-clang` | 182.124 | **179.332** | 194.417 | 192.520 | **1.07x / 1.06x** | **1.08x / 1.07x** |
| `apps/sha256-rust` | 215.546 | 210.907 | **200.633** | 200.994 | 0.93x / 0.93x | 0.95x / 0.95x |
| **Summary (22 workloads)** | **16/22 vs Go · 15/22 vs LLGo** | **18/22 vs Go · 17/22 vs LLGo** | — | — | **1.52x / 1.46x** | **1.58x / 1.52x** |

> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`179.3–182.1 ns`), Taut's verified ARM64 JIT outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

With 3-address register-slot superinstructions and precise zero-recursion Cheney copying compacting GC:

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | Kova / LLVM |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | 65.750 | **54.082** | 75.166 | 139.918 | **1.14x / 2.13x** | 1.22x |
| `core/integer-mix` | **5.233** | 5.927 | 26.880 | 32.034 | **5.14x / 6.12x** | **0.88x** |
| `core/function-calls` | **6.210** | 6.298 | 43.893 | 64.024 | **7.07x / 10.31x** | **0.99x** |
| `core/memory-load-store` | **13.122** | 15.886 | 62.971 | 80.976 | **4.80x / 6.17x** | **0.83x** |
| `memory/narrow-unaligned` | **17.266** | 19.201 | 84.170 | 97.963 | **4.87x / 5.67x** | **0.90x** |
| `memory/dependent-address` | **5.821** | 6.779 | 37.505 | 45.908 | **6.44x / 7.89x** | **0.86x** |
| `memory/float64-unaligned` | **12.472** | 13.348 | 66.719 | 76.386 | **5.35x / 6.12x** | **0.93x** |
| `runtime/simd-memory-full` | **15.484** | 19.069 | 66.031 | 91.450 | **4.26x / 5.91x** | **0.81x** |
| `runtime/simd-memory-widen` | 14.850 | **14.444** | 53.732 | 65.244 | **3.62x / 4.39x** | 1.03x |
| `runtime/simd-memory-lanes` | **19.850** | 21.041 | 80.675 | 98.544 | **4.06x / 4.96x** | **0.94x** |
| `gc/i31-roundtrip` | **4.578** | 7.548 | 30.374 | 37.993 | **6.63x / 8.30x** | **0.61x** |
| `gc/struct-access` | **7.991** | 10.069 | 38.145 | 49.566 | **4.77x / 6.20x** | **0.79x** |
| `gc/struct-allocation` | 37.123 | **26.463** | 86.897 | 128.523 | **2.34x / 3.46x** | 1.40x |
| `gc/struct-indirect-access` | **18.575** | 21.889 | 72.963 | 87.612 | **3.93x / 4.72x** | **0.85x** |
| `threads/private-memory` | **7.423** | 9.193 | 19.465 | 29.317 | **2.62x / 3.95x** | **0.81x** |
| `threads/shared-memory` | **7.235** | 9.168 | 19.315 | 29.235 | **2.67x / 4.04x** | **0.79x** |
| `threads/atomic-rmw` | **5.328** | 6.897 | 26.090 | 46.855 | **4.90x / 8.79x** | **0.77x** |
| `threads/notify-empty` | **3.535** | 5.156 | 24.215 | 37.628 | **6.85x / 10.64x** | **0.69x** |
| `threads/wait-mismatch` | **6.283** | 6.494 | 33.540 | 55.185 | **5.34x / 8.78x** | **0.97x** |
| `threads/wait-timeout` | **5.851** | 6.191 | 32.037 | 50.347 | **5.48x / 8.60x** | **0.95x** |
| `apps/sha256-clang` | **4,472.819** | 5,666.789 | 17,735.331 | 20,041.504 | **3.97x / 4.48x** | **0.79x** |
| `apps/sha256-rust` | **4,333.679** | 5,269.694 | 17,279.378 | 19,605.286 | **3.99x / 4.52x** | **0.82x** |
| **Summary (22 workloads)** | **22/22 clean sweep** | **22/22 clean sweep** | — | — | **4.25x / 5.77x** | **0.878x (19/22 wins)** |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload median)**:
  - **Kova `-O3`**: median **`86.9 µs`** — **`2.96x`** geomean faster than Go (`254.0 µs`), **`3.03x`** faster than LLGo `-O3` (`253.4 µs`).
  - **LLVM `-O3`**: median **`107.1 µs`** — **`2.58x`** geomean faster than Go, **`2.64x`** faster than LLGo `-O3`.
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload (`100k` reqs)**: **5.35M req/s** (`186.9 ns/req`, `2.4 MB` RSS) on Kova `-O3` · **2.22M req/s** (`451.2 ns/req`, `2.1 MB` RSS) on LLVM `-O3`
  - **65,536 B payload (`20k` reqs, 1.31 GB)**: **257.6K req/s** (`3.88 µs/req`, **`16.9 GB/s`**, `2.7 MB` RSS) on LLVM `-O3` · **218.5K req/s** (`4.58 µs/req`, **`14.3 GB/s`**, **`3.2 MB` RSS**) on Kova `-O3`

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 13,491 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run all 23 unit & integration tests across all 11 test packages (live=0 zero Perceus leaks)
taut test --workspace

# 4. Build native AOT CLI binary (Kova -O3 2.00 MiB, or LLVM -O3 ThinLTO 2.90 MiB)
taut build --backend kova --opt O3 cmd/wasmvm -o bin/wasmvm-kova
taut build --backend llvm --opt O3 cmd/wasmvm -o bin/wasmvm
```

### CLI Usage

```bash
# Inspect or validate any Core 2.0 / Core 3.0 / Component Model binary
./bin/wasmvm validate --profile core3 --threads module.wasm
./bin/wasmvm inspect module.wasm

# Run an exported function (auto-selects Verified ARM64 JIT or 3-addr Interpreter; supports --fuel on both!)
./bin/wasmvm run --backend native --fuel 5000 --export run module.wasm 17 1000

# Run a WASI Preview 1 CLI guest on the Multi-Function ARM64 WASI JIT with strict capability sandbox
./bin/wasmvm run --wasi --backend native --env KEY=VAL --dir /sandbox=/tmp/work guest.wasm arg1

# Run a multi-threaded wasi-threads guest on real concurrent OS threads
./bin/wasmvm run --wasi-threads --max-threads 32 threaded_guest.wasm

# Run a WebAssembly Component Model (WASI Preview 2 or Preview 3 async) guest (opt-in --allow-net for HTTP/TCP/UDP/DNS)
./bin/wasmvm run --allow-net --dir .=/tmp/work p3_http_outbound_request_get.wasm

# Run official WebAssembly spec test scripts
./bin/wasmvm spectest --profile core3 path/to/script.json
```

---

## Architecture

See [`docs/architecture.md`](docs/architecture.md) for the complete package dependency DAG, formal verification proofs, linear typestate transitions, multi-function WASI JIT fiber trampoline, and zero-GC runtime layout.
