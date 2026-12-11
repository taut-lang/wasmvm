# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, verified ARM64 & AMD64 JIT compilers, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live in the exact same window on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all 4 runtimes:

| Dimension | `taut-lang/wasmvm` (Kova `-O3`) | `taut-lang/wasmvm` (LLVM `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Official Wasm Spec (12 suites)** | **12/12 · 100.00%** (`82,374/82,374`) | **12/12 · 100.00%** (`82,374/82,374`) | reference | reference | **`404/404` scripts · 0 failures on both backends** |
| **Native ARM64 JIT (22 workloads)** | **19/22 · `1.67x` vs Go** (`1.69x` LLGo · **`1.09x` vs LLVM**) | **19/22 · `1.53x` vs Go** (`1.55x` LLGo) | baseline | baseline | **`call-control` `11.25 ns` (`10.75x`/`17.73x`) · `sha256-clang` `176.9–177.7 ns`** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · `4.28x` vs Go** (`5.86x` LLGo · **`1.16x` vs LLVM**) | **22/22 clean sweep · `3.68x` vs Go** (`5.04x` LLGo) | baseline | baseline | **Kova `-O3` beats LLVM `-O3` on 19/22 workloads (`0.86x` geomean)** |
| **Native JIT Compile Time (median)** | **89.0 µs** (`3.08x` vs Go · `2.99x` vs LLGo) | **103.5 µs** (`2.72x` vs Go · `2.64x` vs LLGo) | 259.3 µs | 244.9 µs | **`2.6x–3.1x` faster JIT compilation** |
| **WASI P1 Native ARM64 JIT** | **72/72 (`1.78s`, `5.5 MB`)** · Go guest **`0.217s`** | **72/72 (`1.78s`, `4.6 MB`)** · Go guest **`0.242s`** | baseline | baseline | **Multi-fn WASI JIT + fiber trampoline (`28.7x–30.1x` vs interp)** |
| **WASI Preview 2 / 3 Components** | **14/15 spot parity** (`4.8–5.5 MB`) | **127 / 156** upstream Wasmtime PASS (`46.3 MB`) | reference | reference | **P3 async FS/clocks/streams, P1 adapter, HTTP/1.1 & TCP/UDP/DNS** |
| **CLI Native Binary Size** | **1.86 MiB** (`1,946,864 B`, 100 tailcalls) | **2.66 MiB** (`2,789,112 B`) | 16.03 MiB | 5.55 MiB (bench subset) | **`8.6x` (Kova) – `6.0x` (LLVM) smaller than Go CLI** |
| **Non-Test Codebase Size** | **33,290 LOC** (37 files: 35 Taut + 2 C) | same source | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **`2.65x` fewer non-test LOC · `1,355` LOC audited C11 TCB** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC) | **Zero-GC** (Perceus RC, `live=0`) | Go tracing GC | Boehm / Go GC | **0 host GC pauses · 0 leaks across all 11 packages (`23/23` tests)** |
| **Machine-Checked Formal Proofs** | **13,061** (same verified HIR) | **13,061** (`12,781` L0Fast + `280` Z3) | 0 | 0 | **0 diagnostics · 0 taint · SHA-256 sealed receipt** |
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
   - Multi-function ARM64 WASI JIT in [`compiler/codegen/arm64_wasi_jit.taut`](compiler/codegen/arm64_wasi_jit.taut) compiles entire multi-thousand-function WASI modules (`call`, `call_indirect`, `return_call`, `memory.grow`, `memory.copy/fill`, bulk memory, 64-bit arithmetic, floats) into native ARM64 code with a symmetric C11 fiber host-import trampoline (`wx_shim.c`), delivering **28.7×–30.1×** speedup on a real 1,948-function Go WASI guest (`go-guest.wasm`).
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
| **WASI** | **Preview 1** (`72/72` official suite native ARM64 JIT on both LLVM `-O3` & Kova `-O3` + Go WASI guest, all 46 imports, 100% pure-Taut capability `*at` POSIX VFS), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (**`127/156`** upstream Wasmtime components passing — CLI, P2/P3 async FS, capability sandbox security, HTTP RFC-9110 types & outbound HTTP/1.1 client, `--allow-net` TCP/UDP/DNS sockets, P3 async clocks, random, WASI P1 bridge, composed middleware) |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `bench`, `bench-p3`, `spectest`) with automatic Component binary detection and `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--allow-net`, `--cwd`, `--forbidden-header`, `--argv0`, `--no-args`, `--max-handles`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--max-threads`, `--fuel`, `--timeout`, `--native-code-bytes` |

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
| **Official WASI Preview 1 Native ARM64 JIT** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (`1.78s` / `4.6 MB` LLVM · `1.78s` / `5.5 MB` Kova) |
| **Real Go WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 1,948 funcs (2.93 MB): **`0.217s`** native vs `6.237s` interp (Kova, **`28.7×`**) · **`0.242s`** vs `7.273s` (LLVM, **`30.1×`**) |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation (`3.9 MB` LLVM · `4.8 MB` Kova) |
| **Upstream WASI Preview 2 / Preview 3 Components** | **127 / 156 PASS** | **81.4%** | Real Wasmtime components (`46.3 MB` peak RSS): CLI, P2/P3 async FS, HTTP/1.1, TCP/UDP/DNS, P1 adapter, composed |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live same-window 4-way run on Apple M4 Max (identical `.wasm` binaries, 5 warmups + 9 samples median, exact `u32` parity):

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | LLVM vs Go / LLGo |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | **11.250** | 21.142 | 120.958 | 199.483 | **10.75x / 17.73x** | **5.72x / 9.44x** |
| `core/integer-mix` | 1.513 | 1.492 | 1.462 | **1.396** | 0.97x / 0.92x | 0.98x / 0.94x |
| `core/function-calls` | **0.717** | 0.760 | 0.751 | 0.745 | **1.05x / 1.04x** | 0.99x / 0.98x |
| `core/memory-load-store` | **0.393** | 0.396 | 0.399 | 0.409 | **1.01x / 1.04x** | **1.01x / 1.03x** |
| `memory/narrow-unaligned` | **0.568** | 0.581 | 0.625 | 0.621 | **1.10x / 1.09x** | **1.08x / 1.07x** |
| `memory/dependent-address` | **1.258** | 1.259 | 1.390 | 1.429 | **1.10x / 1.14x** | **1.10x / 1.14x** |
| `memory/float64-unaligned` | 0.671 | **0.656** | 0.699 | 0.694 | **1.04x / 1.03x** | **1.07x / 1.06x** |
| `runtime/simd-memory-full` | 1.008 | **0.953** | 3.317 | 3.083 | **3.29x / 3.06x** | **3.48x / 3.24x** |
| `runtime/simd-memory-widen` | **0.912** | 0.950 | 0.998 | 0.981 | **1.09x / 1.08x** | **1.05x / 1.03x** |
| `runtime/simd-memory-lanes` | 1.927 | **1.919** | 4.351 | 4.447 | **2.26x / 2.31x** | **2.27x / 2.32x** |
| `gc/i31-roundtrip` | **1.143** | 1.159 | 1.488 | 1.248 | **1.30x / 1.09x** | **1.28x / 1.08x** |
| `gc/struct-access` | 0.963 | 0.975 | 0.963 | **0.936** | 1.00x / 0.97x | 0.99x / 0.96x |
| `gc/struct-allocation` | **3.625** | 3.922 | 15.934 | 18.462 | **4.40x / 5.09x** | **4.06x / 4.71x** |
| `gc/struct-indirect-access` | 1.486 | **1.451** | 1.461 | 1.514 | 0.98x / **1.02x** | **1.01x / 1.04x** |
| `threads/private-memory` | **0.253** | **0.253** | 0.262 | 0.262 | **1.03x / 1.03x** | **1.03x / 1.03x** |
| `threads/shared-memory` | **0.267** | 0.858 | 0.989 | 0.975 | **3.71x / 3.66x** | **1.15x / 1.14x** |
| `threads/atomic-rmw` | 1.630 | 1.632 | 1.689 | **1.621** | **1.04x** / 0.99x | **1.03x** / 0.99x |
| `threads/notify-empty` | 0.254 | **0.242** | 0.776 | 0.746 | **3.06x / 2.94x** | **3.21x / 3.08x** |
| `threads/wait-mismatch` | **0.267** | **0.267** | 0.778 | 0.753 | **2.92x / 2.82x** | **2.92x / 2.82x** |
| `threads/wait-timeout` | 0.270 | **0.268** | 0.760 | 0.758 | **2.82x / 2.81x** | **2.83x / 2.83x** |
| `apps/sha256-clang` | 177.709 | **176.890** | 191.528 | 193.080 | **1.08x / 1.09x** | **1.08x / 1.09x** |
| `apps/sha256-rust` | **185.018** | 187.810 | 199.605 | 201.792 | **1.08x / 1.09x** | **1.06x / 1.07x** |
| **Summary (22 workloads)** | **19/22 vs Go · 19/22 vs LLGo** | **19/22 vs Go · 18/22 vs LLGo** | — | — | **1.67x / 1.69x** | **1.53x / 1.55x** |

> **Kova `-O3` vs LLVM `-O3` (Native)**: Kova `-O3` beats LLVM `-O3` on **12/22** workloads (**`1.09x`** geometric mean faster overall, `0.919x` latency ratio).
>
> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`176.9–177.7 ns`), Taut's verified ARM64 JIT outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

With 3-address register-slot superinstructions and precise zero-recursion Cheney copying compacting GC:

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | Kova / LLVM |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | 65.666 | **59.000** | 74.334 | 149.250 | **1.13x / 2.27x** | 1.11x |
| `core/integer-mix` | **5.359** | 6.192 | 27.415 | 31.853 | **5.12x / 5.94x** | **0.87x** |
| `core/function-calls` | **6.297** | 6.564 | 44.005 | 64.186 | **6.99x / 10.19x** | **0.96x** |
| `core/memory-load-store` | **13.158** | 16.080 | 63.162 | 76.330 | **4.80x / 5.80x** | **0.82x** |
| `memory/narrow-unaligned` | **17.209** | 19.119 | 82.082 | 99.902 | **4.77x / 5.81x** | **0.90x** |
| `memory/dependent-address` | **5.548** | 6.456 | 37.030 | 47.571 | **6.67x / 8.57x** | **0.86x** |
| `memory/float64-unaligned` | **11.495** | 13.759 | 64.528 | 75.397 | **5.61x / 6.56x** | **0.84x** |
| `runtime/simd-memory-full` | **15.783** | 18.906 | 69.415 | 90.376 | **4.40x / 5.73x** | **0.83x** |
| `runtime/simd-memory-widen` | 15.207 | **14.590** | 53.305 | 64.478 | **3.51x / 4.24x** | 1.04x |
| `runtime/simd-memory-lanes` | **19.359** | 21.544 | 80.414 | 99.607 | **4.15x / 5.15x** | **0.90x** |
| `gc/i31-roundtrip` | **4.531** | 7.681 | 29.499 | 39.646 | **6.51x / 8.75x** | **0.59x** |
| `gc/struct-access` | **7.547** | 9.956 | 39.216 | 48.768 | **5.20x / 6.46x** | **0.76x** |
| `gc/struct-allocation` | 33.231 | **27.183** | 87.948 | 130.932 | **2.65x / 3.94x** | 1.22x |
| `gc/struct-indirect-access` | **19.080** | 23.846 | 70.457 | 89.525 | **3.69x / 4.69x** | **0.80x** |
| `threads/private-memory` | **7.331** | 8.879 | 19.520 | 29.371 | **2.66x / 4.01x** | **0.83x** |
| `threads/shared-memory` | **7.208** | 8.943 | 19.195 | 29.409 | **2.66x / 4.08x** | **0.81x** |
| `threads/atomic-rmw` | **5.712** | 6.662 | 26.646 | 47.751 | **4.66x / 8.36x** | **0.86x** |
| `threads/notify-empty` | **3.596** | 5.127 | 22.125 | 37.373 | **6.15x / 10.39x** | **0.70x** |
| `threads/wait-mismatch` | **6.303** | 6.578 | 34.615 | 53.199 | **5.49x / 8.44x** | **0.96x** |
| `threads/wait-timeout` | **5.381** | 6.832 | 31.589 | 51.111 | **5.87x / 9.50x** | **0.79x** |
| `apps/sha256-clang` | **4,590.841** | 5,371.419 | 18,235.189 | 20,054.810 | **3.97x / 4.37x** | **0.85x** |
| `apps/sha256-rust` | **4,381.002** | 5,183.065 | 17,395.894 | 20,043.864 | **3.97x / 4.58x** | **0.85x** |
| **Summary (22 workloads)** | **22/22 clean sweep** | **22/22 clean sweep** | — | — | **4.28x / 5.86x** | **0.86x (19/22 wins)** |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload median)**:
  - **Kova `-O3`**: median **`89.0 µs`** — **`3.08x`** geomean faster than Go (`259.3 µs`), **`2.99x`** faster than LLGo `-O3` (`244.9 µs`).
  - **LLVM `-O3`**: median **`103.5 µs`** — **`2.72x`** geomean faster than Go, **`2.64x`** faster than LLGo `-O3`.
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **5.50M req/s** (`181.9 ns/req`, `2.4 MB` RSS) on Kova `-O3` · **2.22M req/s** (`450.4 ns/req`, `2.1 MB` RSS) on LLVM `-O3`
  - **65,536 B payload**: **254.0K req/s** (`3.94 µs/req`, **`16.6 GB/s`**, `2.4 MB` RSS) on LLVM `-O3` · **221.9K req/s** (`4.51 µs/req`, **`14.5 GB/s`**, `81.4 MB` RSS) on Kova `-O3`

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 13,061 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run all 23 unit & integration tests across all 11 test packages (live=0 zero Perceus leaks)
taut test --workspace

# 4. Build native AOT CLI binary (Kova -O3 1.86 MiB, or LLVM -O3 ThinLTO 2.66 MiB)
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
