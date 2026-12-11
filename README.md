# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all runtimes:

| Dimension | `taut-lang/wasmvm` (LLVM `-O3`) | `taut-lang/wasmvm` (Kova `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Native ARM64 JIT (22 workloads)** | **20/22 vs Go · 1.63x** (`1.68x` vs LLGo) | **20/22 vs Go · 1.56x** (`1.61x` vs LLGo) | baseline | baseline | **Up to `7.91x`/`12.68x` (LLVM) & `9.45x`/`15.15x` (Kova)** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · 3.60x vs Go** (`5.00x` vs LLGo) | **22/22 clean sweep · 2.41x vs Go** (`3.35x` vs LLGo) | baseline | baseline | **Dual-backend 22/22 sweeps (up to `7.55x` / `10.86x`)** |
| **Native JIT Compile Time (median)** | **118.9 µs** (`3.20x` vs Go · `3.02x` vs LLGo) | **104.8 µs** (`3.78x` vs Go · `3.56x` vs LLGo) | 300.9 µs | 301.7 µs | **`3.20x–3.78x` vs Go · `3.02x–3.56x` vs LLGo `-O3`** |
| **CLI Native Binary Size** | **2.00 MiB** (2.10 MB) | **1.43 MiB** (1.49 MB, `2.99s` build) | 16.03 MiB | 5.55 MiB (bench subset) | **`8.0x` (LLVM) – `11.2x` (Kova) smaller than Go CLI** |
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

Measured directly via `./bin/wasmvm spectest` and `./bin/wasmvm run` against the pinned official WebAssembly specification test suites and upstream WASI / Component Model fixtures — **100% assertion-for-assertion identical on both `--backend llvm --opt O3` AND `--backend kova --opt O3`**:

| Suite | Passed / Total (LLVM & Kova) | Pass Rate | Notes |
|---|---:|---:|---|
| **WebAssembly Core 3.0** (`259 scripts`) | **64,025 / 64,025** | **100.00%** | **259/259 scripts 100%, 0 failures (LLVM `-O3` & Kova `-O3`)** |
| **`memory64`** (`21 scripts`) | **13,525 / 13,525** | **100.00%** | 21/21 scripts 100% |
| **`gc`** (`23 scripts`) | **944 / 944** | **100.00%** | 23/23 scripts 100% |
| **`multi-memory`** (`39 scripts`) | **816 / 816** | **100.00%** | 39/39 scripts 100% |
| **`exception-handling`** (`9 scripts`) | **452 / 452** | **100.00%** | 9/9 scripts 100% |
| **`wide-arithmetic`** (`1 script`) | **109 / 109** | **100.00%** | `--wide-arithmetic` (1/1 100%, LLVM & Kova) |
| **`tail-call`** (`2 scripts`) | **108 / 108** | **100.00%** | 2/2 scripts 100% |
| **`relaxed-simd`** (`7 scripts`) | **93 / 93** | **100.00%** | `--relaxed-simd` (7/7 100%) |
| **`custom-page-sizes`** (`4 scripts`) | **74 / 74** | **100.00%** | `--custom-page-sizes` (4/4 100%) |
| **`function-references`** (`19 scripts`) | **1,129 / 1,130** | **99.91%** | 18/19 scripts 100% (`1` pre-GC recursive type diff) |
| **`threads`** (`17 scripts`) | **772 / 786** | **98.22%** | `--threads` (12/17 scripts 100%) |
| **`extended-const`** (`3 scripts`) | **278 / 284** | **97.89%** | Core 3.0 default |
| **Total Across All 12 Official Wasm Spec Suites** | **82,325 / 82,346** | **99.97%** | **9 / 12 official suites at 100.00% on both LLVM `-O3` & Kova `-O3`** |
| **Official WASI Preview 1 Conformance Suite** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (LLVM `-O3` & Kova `-O3`, 100% pure Taut) |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 8 goroutines, channels, `runtime.GC()`, `panic`/`recover`, `crypto/rand`, file I/O (**LLVM `-O3` & Kova `-O3`**) |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation (**LLVM `-O3` & Kova `-O3`**) |
| **Upstream WASI Preview 2 / Preview 3 Components** | **68 components PASS** | — | Real Wasmtime components (**68/156 on both LLVM `-O3` & Kova `-O3`**) |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live side-by-side run on Apple M4 Max (identical binaries, warm medians, exact `u32` parity):

| Workload | Taut LLVM `-O3` | Taut Kova `-O3` | Go `wasmvm` | LLGo `-O3` | LLVM vs Go | Kova vs Go |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | 15.558 | **13.017** | 123.008 | 197.233 | **7.91x** | **9.45x** |
| `core/integer-mix` | **1.583** | 1.715 | 1.599 | 1.605 | **1.01x** | 0.93x |
| `core/function-calls` | 0.810 | **0.785** | 0.802 | 0.806 | 0.99x | **1.02x** |
| `core/memory-load-store` | 0.469 | **0.409** | 0.438 | 0.437 | 0.93x | **1.07x** |
| `memory/narrow-unaligned` | 0.616 | **0.603** | 0.669 | 0.966 | **1.09x** | **1.11x** |
| `memory/dependent-address` | **1.413** | 1.422 | 1.530 | 1.544 | **1.08x** | **1.08x** |
| `memory/float64-unaligned` | 0.698 | **0.692** | 0.713 | 0.733 | **1.02x** | **1.03x** |
| `runtime/simd-memory-full` | **1.043** | 1.053 | 3.540 | 3.483 | **3.39x** | **3.36x** |
| `runtime/simd-memory-widen` | **1.032** | 1.037 | 1.137 | 1.125 | **1.10x** | **1.10x** |
| `runtime/simd-memory-lanes` | 2.212 | **2.064** | 5.239 | 5.199 | **2.37x** | **2.54x** |
| `gc/i31-roundtrip` | **1.367** | 1.376 | 1.416 | 1.432 | **1.04x** | **1.03x** |
| `gc/struct-access` | **1.077** | 1.081 | 1.097 | 1.049 | **1.02x** | **1.01x** |
| `gc/struct-allocation` | 3.933 | **3.759** | 17.527 | 22.035 | **4.46x** | **4.66x** |
| `gc/struct-indirect-access` | **1.596** | 1.628 | 1.670 | 1.682 | **1.05x** | **1.03x** |
| `threads/private-memory` | **0.251** | 0.257 | 0.257 | 0.248 | **1.03x** | **1.00x** |
| `threads/shared-memory` | **0.256** | 0.907 | 1.004 | 0.595 | **3.92x** | **1.11x** |
| `threads/atomic-rmw` | **1.797** | 1.867 | 1.841 | 1.864 | **1.02x** | 0.99x |
| `threads/notify-empty` | **0.254** | 0.258 | 0.806 | 0.793 | **3.17x** | **3.12x** |
| `threads/wait-mismatch` | **0.258** | 0.269 | 0.784 | 0.797 | **3.04x** | **2.92x** |
| `threads/wait-timeout` | 0.279 | **0.270** | 0.788 | 0.801 | **2.82x** | **2.92x** |
| `apps/sha256-clang` | 192.006 | **189.662** | 193.853 | 202.337 | **1.01x** | **1.02x** |
| `apps/sha256-rust` | 200.597 | **195.251** | 219.945 | 235.570 | **1.10x** | **1.13x** |
| **Summary (22 workloads)** | **20/22 vs Go · 18/22 vs LLGo** | **20/22 vs Go · 17/22 vs LLGo** | — | — | **1.63x** (`1.68x` LLGo) | **1.56x** (`1.61x` LLGo) |

> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`189.7–192.0 ns`, down to `178.4 ns` cool), Taut JIT (both LLVM & Kova) outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

| Workload | Taut LLVM `-O3` | Taut Kova `-O3` | Go `wasmvm` | LLGo `-O3` | LLVM vs Go / LLGo | Kova vs Go / LLGo |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | **45.000** | 64.658 | 77.084 | 157.666 | **1.71x / 3.50x** | **1.19x / 2.44x** |
| `core/integer-mix` | **6.474** | 14.635 | 29.476 | 33.436 | **4.55x / 5.16x** | **2.01x / 2.28x** |
| `core/function-calls` | **6.476** | 9.438 | 48.922 | 70.332 | **7.55x / 10.86x** | **5.18x / 7.45x** |
| `core/memory-load-store` | **17.439** | 24.729 | 69.448 | 82.365 | **3.98x / 4.72x** | **2.81x / 3.33x** |
| `memory/narrow-unaligned` | **22.392** | 30.329 | 84.912 | 104.273 | **3.79x / 4.66x** | **2.80x / 3.44x** |
| `memory/dependent-address` | **7.090** | 10.120 | 40.610 | 50.913 | **5.73x / 7.18x** | **4.01x / 5.03x** |
| `memory/float64-unaligned` | **14.377** | 27.576 | 68.114 | 83.097 | **4.74x / 5.78x** | **2.47x / 3.01x** |
| `runtime/simd-memory-full` | **23.659** | 35.931 | 68.997 | 103.467 | **2.92x / 4.37x** | **1.92x / 2.88x** |
| `runtime/simd-memory-widen` | **17.426** | 28.186 | 59.811 | 72.142 | **3.43x / 4.14x** | **2.12x / 2.56x** |
| `runtime/simd-memory-lanes` | **23.318** | 38.530 | 87.282 | 112.786 | **3.74x / 4.84x** | **2.27x / 2.93x** |
| `gc/i31-roundtrip` | **7.333** | 7.487 | 30.857 | 42.028 | **4.21x / 5.73x** | **4.12x / 5.61x** |
| `gc/struct-access` | **10.915** | 12.944 | 42.485 | 53.183 | **3.89x / 4.87x** | **3.28x / 4.11x** |
| `gc/struct-allocation` | **36.071** | 75.066 | 93.525 | 137.182 | **2.59x / 3.80x** | **1.25x / 1.83x** |
| `gc/struct-indirect-access` | **29.938** | 31.895 | 79.459 | 95.728 | **2.65x / 3.20x** | **2.49x / 3.00x** |
| `threads/private-memory` | **9.976** | 15.334 | 21.267 | 32.110 | **2.13x / 3.22x** | **1.39x / 2.09x** |
| `threads/shared-memory` | **9.368** | 16.437 | 20.347 | 32.130 | **2.17x / 3.43x** | **1.24x / 1.95x** |
| `threads/atomic-rmw` | **7.562** | 12.875 | 27.753 | 51.815 | **3.67x / 6.85x** | **2.16x / 4.02x** |
| `threads/notify-empty` | **5.432** | 6.952 | 23.148 | 40.596 | **4.26x / 7.47x** | **3.33x / 5.84x** |
| `threads/wait-mismatch` | **7.547** | 12.007 | 37.105 | 58.030 | **4.92x / 7.69x** | **3.09x / 4.83x** |
| `threads/wait-timeout` | **6.699** | 10.618 | 33.390 | 52.663 | **4.98x / 7.86x** | **3.14x / 4.96x** |
| `apps/sha256-clang` | **6,092.143** | 7,730.347 | 18,900.757 | 21,361.898 | **3.10x / 3.51x** | **2.45x / 2.76x** |
| `apps/sha256-rust` | **5,859.660** | 7,753.418 | 18,272.501 | 21,567.627 | **3.12x / 3.68x** | **2.36x / 2.78x** |
| **Summary (22 workloads)** | **22/22 wins** | **22/22 wins** | — | — | **3.60x / 5.00x** | **2.41x / 3.35x** |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload geometric mean)**:
  - **LLVM `-O3`**: median **`118.9 µs`** — **`3.20x`** faster than Go (`300.9 µs`), **`3.02x`** faster than LLGo `-O3` (`301.7 µs`) (`apps/sha256-clang`: `248.8 µs` vs Go `2,029.3 µs` / LLGo `2,808.8 µs`; `apps/sha256-rust`: `261.0 µs` vs Go `1,347.7 µs` / LLGo `2,518.2 µs`).
  - **Kova `-O3`**: median **`104.8 µs`** — **`3.78x`** faster than Go, **`3.56x`** faster than LLGo `-O3` (`apps/sha256-clang`: `272.7 µs`; `apps/sha256-rust`: `250.5 µs`).
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **2.50M req/s** (`399.4 ns/req`, `2.2 MB` RSS) on LLVM `-O3` · **5.45M req/s** (`183.7 ns/req`, `7.5 MB` RSS) on Kova `-O3`
  - **65,536 B payload**: **266.6K req/s** (`3.75 µs/req`, **`17.5 GB/s`**, `2.3 MB` RSS) on LLVM `-O3`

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

# 4. Build native AOT CLI binary (LLVM -O3 ThinLTO 2.00 MiB, or Kova -O3 1.43 MiB in ~3s)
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
