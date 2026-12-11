# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all runtimes:

| Dimension | `taut-lang/wasmvm` (LLVM `-O3`) | `taut-lang/wasmvm` (Kova `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Native ARM64 JIT (22 workloads)** | **19/22 vs Go · 1.61x** (`1.55x` vs LLGo) | **20/22 vs Go · 1.67x** (`1.61x` vs LLGo) | baseline | baseline | **Up to `8.15x` / `12.72x` (LLVM) & `13.0x` / `20.2x` (Kova)** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · 3.74x vs Go** | — | baseline | baseline (`5.07x` slower) | **3.74x vs Go · 5.07x vs LLGo `-O3` (up to `6.99x` / `10.47x`)** |
| **Native JIT Compile Time (median)** | **88.4 µs** (`2.79x` vs Go · `3.55x` vs LLGo) | **70.8 µs** (`3.30x` vs Go · `4.20x` vs LLGo) | 216.2 µs | 269.5 µs | **`2.79x–3.30x` vs Go · `3.55x–4.20x` vs LLGo `-O3`** |
| **CLI Native Binary Size** | **2.00 MiB** (2.10 MB) | **1.00 MiB** (1.05 MB) | 16.03 MiB | 5.55 MiB (bench subset) | **`8.0x` (LLVM) – `16.0x` (Kova) smaller than Go CLI** |
| **Non-Test Codebase Size** | **26,152 LOC** (35 files: 33 Taut + 2 C) | same source | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **`3.38x` fewer non-test LOC · `989` LOC audited C11 TCB** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC, `live=0`) | **Zero-GC** (Perceus RC) | Go tracing GC | Boehm / Go GC | **0 GC pauses · 0 leaks across all 11 packages (`21/21` tests)** |
| **Machine-Checked Formal Proofs** | **9,273** (9,000 L0 + 273 Z3) | **9,273** (same verified HIR) | 0 | 0 | **1,396 bounds checks elided · 3,640 overflow-free ops** |
| **Protocol Model Checks** | **8/8 PASS** (4 safety + 4 fault) | same | 0 | 0 | **Exhaustive W^X, GC safepoint, atomic wait, async stream** |
| **Verification Receipt** | **SHA-256 sealed** | same | N/A | N/A | [`docs/verification.receipt.json`](docs/verification.receipt.json) |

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
4. **Minimal Audited C11 TCB (Only 2 Self-Contained Shims, 989 LOC total)**:
   - [`platform/native/wx_shim.c`](platform/native/wx_shim.c) (`520 LOC`): `MAP_JIT` W^X sealing, 8 GiB `PROT_NONE` guarded Wasm32 linear memory with `SIGSEGV`/`SIGBUS` trap recovery, and bump-pointer WasmGC slab refill.
   - [`engine/memory/shared_mem.c`](engine/memory/shared_mem.c) (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
   - **100% Pure-Taut WASI Capability VFS**: Both WASI Preview 1 (`wasi/preview1/preview1.taut`) and WASI Preview 2/3 (`wasi/preview23/fs_http_sockets.taut`) implement capability-sandboxed POSIX `*at` filesystems directly in Taut via `std.os.fs` — zero C VFS shims (`833 LOC` `posix_vfs.c` eliminated).

---

## Feature Parity Matrix (`cpunion/wasmvm` Alignment)

| Area | Implemented Scope |
|---|---|
| **Core Profiles** | WebAssembly Core 2.0 (`core2`) + Core 3.0 (`core3`: GC, Exception Handling, Typed Function References, Tail Calls, Memory64, Multi-Memory, Extended Constant Expressions, Relaxed SIMD, Reference Types, Bulk Memory, Fixed-Width SIMD, Multi-Value, Sign Extension, Non-Trapping Float-to-Int) |
| **Phase 3–4 Extensions** | `Threads` (shared memory, LSE atomics, real POSIX futex/condvar `memory.atomic.wait32/64` & `notify`), `Compact Import Section` (`0x7E`/`0x7F`), `Wide Arithmetic`, `Custom Page Sizes`, `Custom Descriptors` (`0x4C`/`0x4D`), `Stack Switching` (`cont.new`/`bind`/`suspend`/`resume`/`switch`) |
| **Execution Engines** | 3-Address Register-Slot Superinstruction Interpreter (`engine/execute/reg_interp.taut` + full Core 3.0 fallback `interp.taut`), Verified Native ARM64 JIT with optional `--fuel N` metering (`compiler/codegen/arm64_jit.taut`), and Verified AMD64 JIT core (`compiler/codegen/amd64_jit.taut`) |
| **Component Model** | End-to-end Component Model binary decoder + Canonical ABI executor (`component/component.taut`, `wasi/preview23/runner.taut`): `cabi_realloc`, resource tables, async task callbacks (`[async-lift]` / `[callback]` / `[task-return]`), streams, futures, and waitable sets |
| **WASI** | **Preview 1** (`72/72` official suite on both LLVM `-O3` & Kova `-O3` + Go 1.26 guest, all 46 imports, 100% pure-Taut capability `*at` POSIX VFS on `std.os.fs`), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (`68` real upstream Wasmtime components passing — CLI, filesystem, capability sandbox security, HTTP RFC-9110 types/outgoing-handler, sockets sandbox, clocks, random, async streams) |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `bench`, `bench-p3`, `spectest`) with automatic Component binary detection and `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--max-threads`, `--fuel`, `--timeout`, `--native-code-bytes` |

---

## Official Spec & Guest Conformance

Measured directly via `./bin/wasmvm spectest` and `./bin/wasmvm run` against the pinned official WebAssembly specification test suites and upstream WASI / Component Model fixtures:

| Suite | Passed / Total | Pass Rate | Notes |
|---|---:|---:|---|
| **WebAssembly Core 3.0** (`259 scripts`) | **64,025 / 64,025** | **100.00%** | **259/259 scripts 100%, 0 failures** |
| **`memory64`** (`21 scripts`) | **13,525 / 13,525** | **100.00%** | 21/21 scripts 100% |
| **`gc`** (`23 scripts`) | **944 / 944** | **100.00%** | 23/23 scripts 100% |
| **`multi-memory`** (`39 scripts`) | **816 / 816** | **100.00%** | 39/39 scripts 100% |
| **`exception-handling`** (`9 scripts`) | **452 / 452** | **100.00%** | 9/9 scripts 100% |
| **`wide-arithmetic`** (`1 script`) | **109 / 109** | **100.00%** | `--wide-arithmetic` (1/1 100%) |
| **`tail-call`** (`2 scripts`) | **108 / 108** | **100.00%** | 2/2 scripts 100% |
| **`relaxed-simd`** (`7 scripts`) | **93 / 93** | **100.00%** | `--relaxed-simd` (7/7 100%) |
| **`custom-page-sizes`** (`4 scripts`) | **74 / 74** | **100.00%** | `--custom-page-sizes` (4/4 100%) |
| **`function-references`** (`19 scripts`) | **1,129 / 1,130** | **99.91%** | 18/19 scripts 100% (`1` pre-GC recursive type diff) |
| **`threads`** (`17 scripts`) | **772 / 786** | **98.22%** | `--threads` (12/17 scripts 100%) |
| **`extended-const`** (`3 scripts`) | **278 / 284** | **97.89%** | Core 3.0 default |
| **Total Across All 12 Official Wasm Spec Suites** | **82,325 / 82,346** | **99.97%** | **9 / 12 official suites at 100.00%** |
| **Official WASI Preview 1 Conformance Suite** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (LLVM `-O3` & Kova `-O3`, 100% pure Taut) |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 8 goroutines, channels, `runtime.GC()`, `panic`/`recover`, `crypto/rand`, file I/O |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation |
| **Upstream WASI Preview 2 / Preview 3 Components** | **68 components PASS** | — | Real Wasmtime components (`51` default + `17` harness fixtures: `p2_cli_file_*`, `p2_cli_directory_list`, `p2_file_truncation_readonly`, `p2_file_hardlink_across_perms`, `p2_file_rename_across_perms`, `p2_api_read_only`, `p2_http_outbound_request_*`, `p2_cli_no_tcp/udp`, `p3_cli_*`, `p3_http_forbidden_headers`, `p3_http_echo/middleware/proxy`, `p3_random_imports`) |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live side-by-side run on Apple M4 Max (identical binaries, warm medians, exact `u32` parity):

| Workload | Taut JIT (LLVM `-O3`) | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **15.000** | 122.208 | 190.775 | **8.15x** | **12.72x** |
| `core/integer-mix` | **1.381** | 1.500 | 1.503 | **1.09x** | **1.09x** |
| `core/function-calls` | **0.752** | 0.766 | 0.768 | **1.02x** | **1.02x** |
| `core/memory-load-store` | **0.402** | 0.408 | 0.408 | **1.01x** | **1.01x** |
| `memory/narrow-unaligned` | **0.583** | 0.629 | 0.624 | **1.08x** | **1.07x** |
| `memory/dependent-address` | **1.321** | 1.481 | 1.479 | **1.12x** | **1.12x** |
| `memory/float64-unaligned` | **0.677** | 0.707 | 0.693 | **1.04x** | **1.02x** |
| `runtime/simd-memory-full` | **1.023** | 3.190 | 3.118 | **3.12x** | **3.05x** |
| `runtime/simd-memory-widen` | 1.014 | 0.978 | 0.991 | 0.96x | 0.98x |
| `runtime/simd-memory-lanes` | **2.041** | 4.891 | 4.770 | **2.40x** | **2.34x** |
| `gc/i31-roundtrip` | **1.241** | 1.315 | 1.308 | **1.06x** | **1.05x** |
| `gc/struct-access` | 0.998 | 0.990 | 0.973 | 0.99x | 0.97x |
| `gc/struct-allocation` | **3.821** | 15.371 | 18.798 | **4.02x** | **4.92x** |
| `gc/struct-indirect-access` | **1.559** | 1.657 | 1.485 | **1.06x** | 0.95x |
| `threads/private-memory` | **0.252** | 0.255 | 0.249 | **1.01x** | 0.99x |
| `threads/shared-memory` | **0.257** | 0.892 | 0.264 | **3.47x** | **1.03x** |
| `threads/atomic-rmw` | **1.685** | 1.720 | 1.762 | **1.02x** | **1.05x** |
| `threads/notify-empty` | **0.249** | 0.769 | 0.762 | **3.08x** | **3.06x** |
| `threads/wait-mismatch` | **0.274** | 0.789 | 0.767 | **2.88x** | **2.80x** |
| `threads/wait-timeout` | **0.275** | 0.761 | 0.763 | **2.77x** | **2.78x** |
| `apps/sha256-clang` | **178.436** | 196.401 | 195.318 | **1.10x** | **1.09x** |
| `apps/sha256-rust` | 210.312 | 199.941 | 201.599 | 0.95x | 0.96x |
| **Summary (22 workloads)** | **19/22 vs Go · 17/22 vs LLGo** | **Geomean 1.61x** | **Geomean 1.55x** | — | — |
| **Kova `-O3` Native (`1.00 MiB`)** | **20/22 vs Go · 20/22 vs LLGo** | **Geomean 1.67x** | **Geomean 1.61x** | **`1.04x` vs LLVM `-O3`** | **22/22 EXACT** |

> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`178.4 ns`), Taut JIT outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **WasmEdge 0.17.1 O3 AOT** (`186.2 ns`, and `SIGSEGV` on sustained GC), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

| Workload | Taut Interp (LLVM `-O3`) | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **45.416** | 70.918 | 138.832 | **1.56x** | **3.06x** |
| `core/integer-mix` | **5.992** | 27.621 | 31.870 | **4.61x** | **5.32x** |
| `core/function-calls` | **6.213** | 43.428 | 65.046 | **6.99x** | **10.47x** |
| `core/memory-load-store` | **15.925** | 66.336 | 76.338 | **4.17x** | **4.79x** |
| `memory/narrow-unaligned` | **19.535** | 86.595 | 101.638 | **4.43x** | **5.20x** |
| `memory/dependent-address` | **6.800** | 37.379 | 46.613 | **5.50x** | **6.85x** |
| `memory/float64-unaligned` | **13.395** | 64.613 | 74.871 | **4.82x** | **5.59x** |
| `runtime/simd-memory-full` | **18.888** | 66.675 | 88.172 | **3.53x** | **4.67x** |
| `runtime/simd-memory-widen` | **14.604** | 57.069 | 64.379 | **3.91x** | **4.41x** |
| `runtime/simd-memory-lanes` | **21.326** | 82.427 | 102.327 | **3.87x** | **4.80x** |
| `gc/i31-roundtrip` | **7.385** | 30.953 | 39.959 | **4.19x** | **5.41x** |
| `gc/struct-access` | **10.003** | 38.900 | 49.324 | **3.89x** | **4.93x** |
| `gc/struct-allocation` | **30.527** | 85.838 | 131.403 | **2.81x** | **4.30x** |
| `gc/struct-indirect-access` | **23.256** | 73.438 | 87.570 | **3.16x** | **3.77x** |
| `threads/private-memory` | **8.961** | 19.350 | 29.533 | **2.16x** | **3.30x** |
| `threads/shared-memory` | **8.878** | 19.469 | 29.008 | **2.19x** | **3.27x** |
| `threads/atomic-rmw` | **6.665** | 26.343 | 47.755 | **3.95x** | **7.16x** |
| `threads/notify-empty` | **5.120** | 22.314 | 37.737 | **4.36x** | **7.37x** |
| `threads/wait-mismatch` | **6.711** | 33.617 | 54.970 | **5.01x** | **8.19x** |
| `threads/wait-timeout` | **6.699** | 33.031 | 51.217 | **4.93x** | **7.65x** |
| `apps/sha256-clang` | **5,557.088** | 18,179.728 | 20,004.069 | **3.27x** | **3.60x** |
| `apps/sha256-rust` | **5,425.435** | 17,706.950 | 20,003.764 | **3.26x** | **3.69x** |
| **Summary (22 workloads)** | **22/22 wins** | **Geomean 3.74x** | **Geomean 5.07x** | — | — |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload geometric mean)**:
  - **LLVM `-O3`**: median **`88.4 µs`** — **`2.79x`** faster than Go (`216.2 µs`), **`3.55x`** faster than LLGo `-O3` (`269.5 µs`) (`apps/sha256-clang`: `206.1 µs` vs Go `1,456.8 µs` / LLGo `2,449.5 µs`; `apps/sha256-rust`: `216.8 µs` vs Go `1,185.5 µs` / LLGo `2,463.6 µs`).
  - **Kova `-O3`**: median **`70.8 µs`** — **`3.30x`** faster than Go, **`4.20x`** faster than LLGo `-O3` (`apps/sha256-clang`: `239.2 µs`; `apps/sha256-rust`: `253.4 µs`).
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **2.60M req/s** (`384.15 ns/req`)
  - **65,536 B payload**: **281.6K req/s** (`3.55 µs/req`, **`18.5 GB/s`**)

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 9,273 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run all 21 unit & integration tests across all 11 workspace packages (live=0 zero Perceus leaks)
taut test --workspace

# 4. Build native AOT CLI binary (LLVM -O3 ThinLTO 2.00 MiB, or Kova -O3 1.00 MiB)
taut build --backend llvm --opt O3 cmd/wasmvm -o bin/wasmvm
taut build --backend kova --opt O3 cmd/wasmvm -o bin/wasmvm-kova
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
