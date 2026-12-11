# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.0`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, and LLVM AOT native code generation.

---

## Executive Comparison

Measured live on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all runtimes:

| Dimension | `taut-lang/wasmvm` (Taut) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---|
| **Native ARM64 JIT (22 workloads)** | **1.61x geomean vs Go** | baseline | baseline (`1.57x` slower geomean) | **1.61x vs Go · 1.57x vs LLGo `-O3` (up to 7.4x / 11.9x)** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep** | baseline (`3.43x` slower geomean) | baseline (`4.63x` slower geomean) | **3.43x vs Go · 4.63x vs LLGo `-O3` (up to 7.5x / 10.4x)** |
| **Native JIT Compile Time (median)** | **111.0 µs** | 325.5 µs | 343.2 µs | **2.93x vs Go · 3.10x vs LLGo `-O3`** |
| **CLI Native Binary Size** | **1.78 MiB** (1.87 MB) | 16.03 MiB (16.81 MB) | 5.55 MiB (bench subset) | **9.0x smaller than Go CLI** |
| **Non-Test Codebase Size** | **24,174 LOC** (35 files) | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **3.65x fewer non-test LOC** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC, `live=0`) | Go tracing GC | Boehm / Go GC | **0 GC pauses · 0 leaks across all 11 packages** |
| **Machine-Checked Formal Proofs** | **7,917** (7,669 L0 + 248 Z3) | 0 | 0 | **1,254 bounds checks elided · 3,213 overflow-free ops** |
| **Protocol Model Checks** | **8/8 PASS** (4 safety + 4 fault) | 0 | 0 | **Exhaustive W^X, GC safepoint, atomic wait, async stream** |
| **Verification Receipt** | **SHA-256 sealed** | N/A | N/A | [`docs/verification.receipt.json`](docs/verification.receipt.json) |

---

## Why Taut? (Compile-Time Security & Systems Advantages)

1. **`linear record` Security State Machines (Zero-Overhead Compile-Time Enforcement)**:
   - `UnvalidatedModule -> validate_module -> ValidatedModule`: the execution engines and JIT accept *only* `ValidatedModule`; skipping WebAssembly validation is a compile-time error (`E0821`).
   - `WritableCodeBuf -> seal_and_publish -> PublishedCode`: W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`) code buffers cannot be executed while writable, cannot be written after sealing, and cannot be leaked without explicit destruction.
   - `NativeInstance` & `RootScope`: linear resource lifecycles enforce balanced cleanup and GC safepoint discipline statically.
2. **100% L0Fast-Verified ARM64 & AMD64 Instruction Encoders**:
   - Every ARM64 / NEON / LSE atomic encoder in [`compiler/codegen/arm64_enc.taut`](compiler/codegen/arm64_enc.taut) uses `pack_bits[UInt32]` with refinement-typed operands (`Reg`, `Imm12`, `Imm19`, `Imm26`, `Shift2`, `Shift6`, `Lane4`) and `ensures` bit-slice postconditions proved automatically in L0Fast.
   - Verified x86-64 (AMD64) instruction encoder & SysV JIT core in [`compiler/codegen/amd64_enc.taut`](compiler/codegen/amd64_enc.taut) and [`compiler/codegen/amd64_jit.taut`](compiler/codegen/amd64_jit.taut).
3. **Executable Protocol Model Checking (`taut modelcheck protocols/protocols.taut`)**:
   - 4 formal safety proofs + 4 fault-injected negative controls verifying: W^X code-lease retirement (no UAF), native GC safepoint discipline, atomic wait/notify lost-wakeup freedom, and bounded async byte-stream backpressure.
4. **Minimal Audited C11 TCB (3 Self-Contained Shims, 1,822 LOC total)**:
   - [`platform/native/wx_shim.c`](platform/native/wx_shim.c): `MAP_JIT` W^X sealing, 8 GiB `PROT_NONE` guarded Wasm32 linear memory with `SIGSEGV`/`SIGBUS` trap recovery, and bump-pointer WasmGC slab refill.
   - [`wasi/preview1/posix_vfs.c`](wasi/preview1/posix_vfs.c): capability-sandboxed POSIX `*at` VFS (`openat`, `fstatat`, `symlinkat`, `readlinkat`, `linkat`, `unlinkat`, `renameat`, `utimensat`, `fdopendir`/`readdir`) blocking `..` and absolute symlink escapes.
   - [`engine/memory/shared_mem.c`](engine/memory/shared_mem.c): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.

---

## Feature Parity Matrix (`cpunion/wasmvm` Alignment)

| Area | Implemented Scope |
|---|---|
| **Core Profiles** | WebAssembly Core 2.0 (`core2`) + Core 3.0 (`core3`: GC, Exception Handling, Typed Function References, Tail Calls, Memory64, Multi-Memory, Extended Constant Expressions, Relaxed SIMD, Reference Types, Bulk Memory, Fixed-Width SIMD, Multi-Value, Sign Extension, Non-Trapping Float-to-Int) |
| **Phase 3–4 Extensions** | `Threads` (shared memory, LSE atomics, real POSIX futex/condvar `memory.atomic.wait32/64` & `notify`), `Compact Import Section` (`0x7E`/`0x7F`), `Wide Arithmetic`, `Custom Page Sizes`, `Custom Descriptors` (`0x4C`/`0x4D`), `Stack Switching` (`cont.new`/`bind`/`suspend`/`resume`/`switch`) |
| **Execution Engines** | 3-Address Register-Slot Superinstruction Interpreter (`engine/execute/reg_interp.taut` + full Core 3.0 fallback `interp.taut`), Verified Native ARM64 JIT with optional `--fuel N` metering (`compiler/codegen/arm64_jit.taut`), and Verified AMD64 JIT core (`compiler/codegen/amd64_jit.taut`) |
| **Component Model** | End-to-end Component Model binary decoder + Canonical ABI executor (`component/component.taut`, `wasi/preview23/runner.taut`): `cabi_realloc`, resource tables, async task callbacks (`[async-lift]` / `[callback]` / `[task-return]`), streams, futures, and waitable sets |
| **WASI** | **Preview 1** (`72/72` official suite + Go 1.26 guest, all 46 imports, capability `*at` POSIX VFS, rights masks, symlinks/hardlinks/timestamps), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (41 real upstream Wasmtime components passing out-of-the-box) |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `bench`, `bench-p3`, `spectest`) with automatic Component binary detection and `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--max-threads`, `--fuel`, `--timeout`, `--native-code-bytes` |

---

## Official Spec & Guest Conformance

Measured directly via `./bin/wasmvm spectest` and `./bin/wasmvm run` against the pinned official WebAssembly specification test suites and upstream WASI / Component Model fixtures:

| Suite | Passed / Total | Pass Rate | Notes |
|---|---:|---:|---|
| **WebAssembly Core 3.0** (`259 scripts`) | **63,931 / 64,025** | **99.85%** | 229/259 scripts 100%, 0 crashes |
| **`memory64`** (`21 scripts`) | **13,525 / 13,525** | **100.00%** | 21/21 scripts 100% |
| **`tail-call`** (`2 scripts`) | **108 / 108** | **100.00%** | 2/2 scripts 100% |
| **`wide-arithmetic`** (`1 script`) | **109 / 109** | **100.00%** | `--wide-arithmetic` |
| **`relaxed-simd`** (`7 scripts`) | **93 / 93** | **100.00%** | `--relaxed-simd` |
| **`gc`** (`23 scripts`) | **940 / 944** | **99.58%** | 20/23 scripts 100% |
| **`multi-memory`** (`39 scripts`) | **800 / 816** | **98.04%** | 34/39 scripts 100% |
| **`exception-handling`** (`9 scripts`) | **441 / 452** | **97.57%** | 7/9 scripts 100% |
| **`custom-page-sizes`** (`4 scripts`) | **72 / 74** | **97.30%** | `--custom-page-sizes` |
| **`threads`** (`17 scripts`) | **762 / 786** | **96.95%** | `--threads` (`threads__atomic`: 371/372) |
| **`function-references`** (`19 scripts`) | **1,090 / 1,130** | **96.46%** | `call_ref` / `br_on_null` / `br_on_non_null` |
| **`extended-const`** (`3 scripts`) | **269 / 284** | **94.72%** | Core 3.0 default |
| **Total Across All 12 Official Wasm Spec Suites** | **82,140 / 82,341** | **99.76%** | — |
| **Official WASI Preview 1 Conformance Suite** | **72 / 72** | **100.00%** | 19/19 C + 42/42 Rust + 11/11 AssemblyScript |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 8 goroutines, channels, `runtime.GC()`, `panic`/`recover`, `crypto/rand`, file I/O |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation |
| **Upstream WASI Preview 2 / Preview 3 Components** | **41 components PASS** | — | Real Wasmtime components incl. `p3_cli_hello_stdout`, `p3_cli_hello_stdout_post_return`, `p3_random_imports`, `p3_big_random_buf`, `p3_http_echo`, `p3_http_middleware`, `p2_cli_hello_stdout`, `p2_stream_pollable_correct` |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live side-by-side run on Apple M4 Max (identical binaries, warm medians, exact `u32` parity):

| Workload | Taut JIT | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **16.350** | 120.383 | 195.183 | **7.36x** | **11.94x** |
| `core/integer-mix` | **1.395** | 1.415 | 1.426 | **1.01x** | **1.02x** |
| `core/function-calls` | **0.737** | 0.773 | 0.763 | **1.05x** | **1.03x** |
| `core/memory-load-store` | 0.401 | 0.395 | 0.417 | 0.98x | **1.04x** |
| `memory/narrow-unaligned` | **0.591** | 0.632 | 0.616 | **1.07x** | **1.04x** |
| `memory/dependent-address` | **1.265** | 1.527 | 1.549 | **1.21x** | **1.22x** |
| `memory/float64-unaligned` | **0.706** | 0.722 | 0.730 | **1.02x** | **1.03x** |
| `runtime/simd-memory-full` | **1.043** | 3.310 | 3.251 | **3.17x** | **3.12x** |
| `runtime/simd-memory-widen` | **1.017** | 1.034 | 1.014 | **1.02x** | **1.00x** |
| `runtime/simd-memory-lanes` | **2.042** | 5.144 | 4.683 | **2.52x** | **2.29x** |
| `gc/i31-roundtrip` | **1.274** | 1.339 | 1.338 | **1.05x** | **1.05x** |
| `gc/struct-access` | **0.986** | 0.984 | 1.009 | **1.00x** | **1.02x** |
| `gc/struct-allocation` | **3.570** | 15.881 | 18.958 | **4.45x** | **5.31x** |
| `gc/struct-indirect-access` | 1.792 | 1.483 | 1.488 | 0.83x | 0.83x |
| `threads/private-memory` | 0.255 | 0.251 | 0.246 | 0.99x | 0.97x |
| `threads/shared-memory` | **0.257** | 1.017 | 0.340 | **3.96x** | **1.33x** |
| `threads/atomic-rmw` | **1.625** | 1.702 | 1.708 | **1.05x** | **1.05x** |
| `threads/notify-empty` | **0.246** | 0.776 | 0.782 | **3.16x** | **3.18x** |
| `threads/wait-mismatch` | **0.268** | 0.770 | 0.764 | **2.88x** | **2.85x** |
| `threads/wait-timeout` | **0.274** | 0.774 | 0.757 | **2.82x** | **2.76x** |
| `apps/sha256-clang` | **178.604** | 192.393 | 194.529 | **1.08x** | **1.09x** |
| `apps/sha256-rust` | 214.615 | 205.861 | 208.364 | 0.96x | 0.97x |
| **Summary (22 workloads)** | **17/22 vs Go · 18/22 vs LLGo** | **Geomean 1.61x** | **Geomean 1.57x** | — | — |

> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`178.6 ns`), Taut JIT outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **WasmEdge 0.17.1 O3 AOT** (`186.2 ns`, and `SIGSEGV` on sustained GC), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

| Workload | Taut Interp | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **54.500** | 73.000 | 124.500 | **1.34x** | **2.28x** |
| `core/integer-mix` | **5.775** | 27.183 | 31.561 | **4.71x** | **5.47x** |
| `core/function-calls` | **6.080** | 45.419 | 63.347 | **7.47x** | **10.42x** |
| `core/memory-load-store` | **17.926** | 65.625 | 79.597 | **3.66x** | **4.44x** |
| `memory/narrow-unaligned` | **20.564** | 84.961 | 99.849 | **4.13x** | **4.86x** |
| `memory/dependent-address` | **6.839** | 38.562 | 46.780 | **5.64x** | **6.84x** |
| `memory/float64-unaligned` | **34.795** | 65.849 | 79.397 | **1.89x** | **2.28x** |
| `runtime/simd-memory-full` | **21.927** | 67.856 | 89.000 | **3.09x** | **4.06x** |
| `runtime/simd-memory-widen` | **15.256** | 56.806 | 64.504 | **3.72x** | **4.23x** |
| `runtime/simd-memory-lanes` | **23.010** | 80.483 | 108.178 | **3.50x** | **4.70x** |
| `gc/i31-roundtrip` | **7.463** | 31.183 | 41.379 | **4.18x** | **5.54x** |
| `gc/struct-access` | **9.840** | 40.402 | 49.013 | **4.11x** | **4.98x** |
| `gc/struct-allocation` | **34.364** | 85.733 | 128.575 | **2.49x** | **3.74x** |
| `gc/struct-indirect-access` | **20.920** | 74.858 | 87.667 | **3.58x** | **4.19x** |
| `threads/private-memory` | **10.275** | 19.288 | 29.582 | **1.88x** | **2.88x** |
| `threads/shared-memory` | **10.233** | 19.172 | 29.565 | **1.87x** | **2.89x** |
| `threads/atomic-rmw` | **7.365** | 25.461 | 48.099 | **3.46x** | **6.53x** |
| `threads/notify-empty` | **5.260** | 24.307 | 38.005 | **4.62x** | **7.23x** |
| `threads/wait-mismatch` | **7.073** | 33.083 | 54.041 | **4.68x** | **7.64x** |
| `threads/wait-timeout` | **5.948** | 31.698 | 50.900 | **5.33x** | **8.56x** |
| `apps/sha256-clang` | **6,128.540** | 18,176.798 | 19,889.302 | **2.97x** | **3.25x** |
| `apps/sha256-rust` | **5,771.322** | 17,330.688 | 20,021.159 | **3.00x** | **3.47x** |
| **Summary (22 workloads)** | **22/22 wins** | **Geomean 3.43x** | **Geomean 4.63x** | — | — |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload geometric mean)**: **2.93x faster than Go `wasmvm`**, **3.10x faster than LLGo `-O3`** (`apps/sha256-clang`: `283 µs` vs Go `1,565 µs` / LLGo `2,713 µs`; `apps/sha256-rust`: `289 µs` vs Go `1,231 µs` / LLGo `3,522 µs`).
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **1.88M – 2.53M req/s** (`395 – 531 ns/req`)
  - **65,536 B payload**: **200.6K – 271.7K req/s** (`3.68 – 4.98 µs/req`, `13.1 – 17.8 GB/s`)

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 7,917 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run unit & integration tests across every package (verifies live=0 zero Perceus leaks)
for pkg in wasm binary core/validate engine/execute platform/native compiler/codegen engine/nativeexec component wasi/preview1 wasi/preview23 vm; do
  taut test "$pkg"
done

# 4. Build the 1.78 MiB native LLVM AOT CLI binary
taut build --backend llvm --opt O2 cmd/wasmvm -o bin/wasmvm
```

### CLI Usage

```bash
# Inspect or validate any Core 2.0 / Core 3.0 / Component Model binary
./bin/wasmvm validate --profile core3 --threads module.wasm
./bin/wasmvm inspect module.wasm

# Run an exported function (auto-selects Verified ARM64 JIT or 3-addr Interpreter; supports --fuel on both!)
./bin/wasmvm run --backend native --fuel 5000 --export run module.wasm 17 1000

# Run a WASI Preview 1 CLI guest with strict capability sandbox
./bin/wasmvm run --wasi --env KEY=VAL --dir /sandbox=/tmp/work guest.wasm arg1

# Run a multi-threaded wasi-threads guest on real concurrent OS threads
./bin/wasmvm run --wasi-threads --max-threads 32 threaded_guest.wasm

# Run a WebAssembly Component Model (WASI Preview 2 or Preview 3 async) guest automatically
./bin/wasmvm run p3_cli_hello_stdout.wasm

# Run official WebAssembly spec test scripts
./bin/wasmvm spectest --profile core3 path/to/script.json
```

---

## Architecture

See [`docs/architecture.md`](docs/architecture.md) for the complete package dependency DAG, formal verification proofs, linear typestate transitions, and zero-GC runtime layout.
