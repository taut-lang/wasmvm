# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.0`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, and LLVM AOT native code generation.

---

## Executive Comparison

Measured live on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all runtimes:

| Dimension | `taut-lang/wasmvm` (Taut) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---|
| **Native ARM64 JIT (22 workloads)** | **18/22 wins** | baseline (`1.60x` slower geomean) | baseline (`1.54x` slower geomean) | **1.60x vs Go · 1.54x vs LLGo `-O3`** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep** | baseline (`3.34x` slower geomean) | baseline (`4.57x` slower geomean) | **3.34x vs Go · 4.57x vs LLGo `-O3`** |
| **Native JIT Compile Time (median)** | **111.0 µs** | 325.5 µs | 343.2 µs | **2.93x vs Go · 3.10x vs LLGo `-O3`** |
| **CLI Native Binary Size** | **1.51 MiB** (1.58 MB) | 16.03 MiB (16.81 MB) | 5.55 MiB (bench subset) | **10.6x smaller than Go CLI** |
| **Non-Test Codebase Size** | **20,407 LOC** (41 files) | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **4.3x fewer non-test LOC (8.6x total)** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC, `live=0`) | Go tracing GC | Boehm / Go GC | **0 GC pauses · 0 leaks across all tests** |
| **Machine-Checked Formal Proofs** | **6,880** (6,651 L0 + 229 Z3) | 0 | 0 | **1,111 bounds checks elided · 2,844 overflow-free ops** |
| **Protocol Model Checks** | **8/8 PASS** (4 safety + 4 fault) | 0 | 0 | **Exhaustive W^X, GC safepoint, atomic wait, async stream** |
| **Verification Receipt** | **SHA-256 sealed** | N/A | N/A | [`docs/verification.receipt.json`](docs/verification.receipt.json) |

---

## Why Taut? (Compile-Time Security & Systems Advantages)

1. **`linear record` Security State Machines (Zero-Overhead Compile-Time Enforcement)**:
   - `UnvalidatedModule -> validate_module -> ValidatedModule`: the execution engines and JIT accept *only* `ValidatedModule`; skipping WebAssembly validation is a compile-time error (`E0821`).
   - `WritableCodeBuf -> seal_and_publish -> PublishedCode`: W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`) code buffers cannot be executed while writable, cannot be written after sealing, and cannot be leaked without explicit destruction.
   - `NativeInstance` & `RootScope`: linear resource lifecycles enforce balanced cleanup and GC safepoint discipline statically.
2. **100% L0Fast-Verified ARM64 Instruction Encoders**:
   - Every ARM64 / NEON / LSE atomic encoder in [`compiler/codegen/arm64_enc.taut`](compiler/codegen/arm64_enc.taut) uses `pack_bits[UInt32]` with refinement-typed operands (`Reg`, `Imm12`, `Imm19`, `Imm26`, `Shift2`, `Shift6`, `Lane4`) and `ensures` bit-slice postconditions proved automatically in L0Fast.
3. **Executable Protocol Model Checking (`taut modelcheck protocols/protocols.taut`)**:
   - 4 formal safety proofs + 4 fault-injected negative controls verifying: W^X code-lease retirement (no UAF), native GC safepoint discipline, atomic wait/notify lost-wakeup freedom, and bounded async byte-stream backpressure.
4. **Minimal Audited C11 TCB**:
   - Only **510 LOC** of audited C11 ([`platform/native/wx_shim.c`](platform/native/wx_shim.c)) for `MAP_JIT` W^X sealing, 8 GiB `PROT_NONE` guarded Wasm32 linear memory with `SIGSEGV`/`SIGBUS` trap recovery, and bump-pointer WasmGC slab refill. All decoding, validation, register-slot interpretation, ARM64 codegen, Component Model, and WASI live in verified Taut.

---

## Feature Parity Matrix (`cpunion/wasmvm` Alignment)

| Area | Implemented Scope |
|---|---|
| **Core Profiles** | WebAssembly Core 2.0 (`core2`) + Core 3.0 (`core3`: GC, Exception Handling, Typed Function References, Tail Calls, Memory64, Multi-Memory, Extended Constant Expressions, Relaxed SIMD, Reference Types, Bulk Memory, Fixed-Width SIMD, Multi-Value, Sign Extension, Non-Trapping Float-to-Int) |
| **Phase 3–4 Extensions** | `Threads` (shared memory, LSE atomics, `memory.atomic.wait32/64`, `notify`), `Compact Import Section` (`0x7E`/`0x7F`), `Wide Arithmetic`, `Custom Page Sizes`, `Custom Descriptors` (`0x4C`/`0x4D`), `Stack Switching` (`cont.new`/`bind`/`suspend`/`resume`/`switch`) |
| **Execution Engines** | 3-Address Register-Slot Superinstruction Interpreter (`engine/execute/reg_interp.taut` + full Core 3.0 fallback `interp.taut`) + Verified Native ARM64 JIT (`compiler/codegen/arm64_jit.taut` + `engine/nativeexec/nativeexec.taut`) |
| **Component Model** | Binary component decoder (`0x00 0x61 0x73 0x6D 0x0D 0x00 0x01 0x00`), attributed section names, Canonical ABI resource handle table (own/borrow/drop invariants), UTF-8/UTF-16/Latin1 string lifting, bounded `AsyncByteStream` |
| **WASI** | **Preview 1** (all 46 `wasi_snapshot_preview1` imports, POSIX sandboxed preopens with path-escape blocking, real Go 1.26 guest verified), **`wasi-threads`** (bounded thread groups), **Preview 2 (`0.2.12`)** & **Preview 3 (`0.3.2`)** native async streams & zero-GC HTTP handler |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CompiledModule`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `bench`, `bench-p3`, `spectest`) with `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--fuel`, `--timeout`, `--native-code-bytes` |

---

## Official Spec & Guest Conformance

Measured directly via `./bin/wasmvm spectest` against the pinned official WebAssembly specification test suites and upstream WASI fixtures:

| Suite | Passed / Total | Pass Rate | Notes |
|---|---:|---:|---|
| **WebAssembly Core 3.0** (`259 scripts`) | **62,908 / 63,322** | **99.35%** | 202/259 scripts 100% (99.54% excl. JSON surrogate escapes in `names`) |
| **`wide-arithmetic`** | **109 / 109** | **100.00%** | `--wide-arithmetic` |
| **`custom-page-sizes`** | **66 / 66** | **100.00%** | `--custom-page-sizes` |
| **`relaxed-simd`** | **93 / 93** | **100.00%** | Core 3.0 default |
| **`memory64`** | **13,520 / 13,524** | **99.97%** | 20/22 scripts 100% |
| **`tail-call`** | **107 / 108** | **99.07%** | Core 3.0 default |
| **`multi-memory`** | **800 / 816** | **98.04%** | 34/40 scripts 100% |
| **`gc`** | **902 / 944** | **95.55%** | Core 3.0 struct/array/i31/subtyping |
| **`extended-const`** | **263 / 284** | **92.61%** | Core 3.0 default |
| **`exception-handling`** | **409 / 447** | **91.50%** | `try_table` / `throw` / `throw_ref` |
| **`function-references`** | **1,023 / 1,130** | **90.53%** | `call_ref` / `br_on_null` / `br_on_non_null` |
| **`threads`** | **711 / 786** | **90.46%** | `--threads` |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100%** | 8 goroutines, channels, `runtime.GC()`, `panic`/`recover`, `crypto/rand`, 32 KiB file I/O |
| **Official WASI Preview 1 Manifest** | **51 / 72** (+ Go guest) | **70.8%** | 100% AssemblyScript, 100% C, 22/43 Rust |

---

## Live Head-to-Head Benchmarks

Run `./scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live side-by-side run on Apple M4 Max (identical binaries, warm medians, exact `u32` parity):

| Workload | Taut JIT | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **22.400** | 166.333 | 262.942 | **7.43x** | **11.74x** |
| `core/integer-mix` | **2.094** | 2.107 | 2.113 | **1.01x** | **1.01x** |
| `core/function-calls` | **1.053** | 1.054 | 1.055 | **1.00x** | **1.00x** |
| `core/memory-load-store` | 0.578 | 0.560 | 0.559 | 0.97x | 0.97x |
| `memory/narrow-unaligned` | 0.953 | 0.863 | 0.871 | 0.91x | 0.91x |
| `memory/dependent-address` | **1.917** | 2.114 | 2.114 | **1.10x** | **1.10x** |
| `memory/float64-unaligned` | **0.956** | 0.974 | 0.972 | **1.02x** | **1.02x** |
| `runtime/simd-memory-full` | **1.436** | 4.564 | 4.539 | **3.18x** | **3.16x** |
| `runtime/simd-memory-widen` | **1.400** | 1.401 | 1.402 | **1.00x** | **1.00x** |
| `runtime/simd-memory-lanes` | **2.820** | 6.905 | 6.682 | **2.45x** | **2.37x** |
| `gc/i31-roundtrip` | **1.749** | 1.824 | 1.831 | **1.04x** | **1.05x** |
| `gc/struct-access` | **1.400** | 1.403 | 1.404 | **1.00x** | **1.00x** |
| `gc/struct-allocation` | **4.949** | 22.277 | 26.985 | **4.50x** | **5.45x** |
| `gc/struct-indirect-access` | 2.195 | 2.019 | 2.035 | 0.92x | 0.93x |
| `threads/private-memory` | **0.349** | 0.350 | 0.350 | **1.00x** | **1.00x** |
| `threads/shared-memory` | **0.350** | 1.395 | 0.353 | **3.99x** | **1.01x** |
| `threads/atomic-rmw` | 2.468 | 2.461 | 2.467 | 1.00x | 1.00x |
| `threads/notify-empty` | **0.349** | 1.051 | 1.048 | **3.01x** | **3.00x** |
| `threads/wait-mismatch` | **0.363** | 1.047 | 1.054 | **2.88x** | **2.90x** |
| `threads/wait-timeout` | **0.367** | 1.048 | 1.048 | **2.85x** | **2.85x** |
| `apps/sha256-clang` | **245.860** | 266.240 | 266.301 | **1.08x** | **1.08x** |
| `apps/sha256-rust` | **254.684** | 279.343 | 278.442 | **1.10x** | **1.09x** |
| **Summary (22 workloads)** | **18/22 wins** | **Geomean 1.60x** | **Geomean 1.54x** | — | — |

> **Broader Ecosystem Reference (Apple M4 Max AC-Power Cohort)**: On idle AC power (4.5 GHz P-core), Taut JIT achieves `180.1 ns` on `apps/sha256-clang` and `187.9 ns` on `apps/sha256-rust`, outperforming published M4 Max medians for **Wasmtime 48.0.1** (`215.8 / 212.2 ns`), **WasmEdge 0.17.1 O3 AOT** (`186.2 / 212.6 ns`, and `FAIL: SIGSEGV` on sustained GC), **Wasmer 7.3.0** (`214.4 / 220.3 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 / 368.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

| Workload | Taut Interp | Go `wasmvm` | LLGo `-O3` | vs Go | vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **82.666** | 100.250 | 193.084 | **1.21x** | **2.34x** |
| `core/integer-mix` | **8.068** | 39.856 | 43.529 | **4.94x** | **5.40x** |
| `core/function-calls` | **9.312** | 59.991 | 89.348 | **6.44x** | **9.60x** |
| `core/memory-load-store` | **24.637** | 91.161 | 106.439 | **3.70x** | **4.32x** |
| `memory/narrow-unaligned` | **29.031** | 113.564 | 140.054 | **3.91x** | **4.82x** |
| `memory/dependent-address` | **9.690** | 52.505 | 67.607 | **5.42x** | **6.98x** |
| `memory/float64-unaligned` | **48.287** | 90.263 | 103.640 | **1.87x** | **2.15x** |
| `runtime/simd-memory-full` | **29.605** | 88.209 | 125.081 | **2.98x** | **4.23x** |
| `runtime/simd-memory-widen` | **20.791** | 76.635 | 90.038 | **3.69x** | **4.33x** |
| `runtime/simd-memory-lanes` | **31.055** | 110.670 | 139.690 | **3.56x** | **4.50x** |
| `gc/i31-roundtrip` | **10.752** | 40.727 | 56.073 | **3.79x** | **5.21x** |
| `gc/struct-access` | **13.441** | 54.245 | 67.540 | **4.04x** | **5.02x** |
| `gc/struct-allocation` | **47.148** | 119.958 | 180.307 | **2.54x** | **3.82x** |
| `gc/struct-indirect-access` | **29.348** | 104.399 | 125.753 | **3.56x** | **4.28x** |
| `threads/private-memory` | **14.800** | 26.537 | 41.131 | **1.79x** | **2.78x** |
| `threads/shared-memory` | **14.760** | 26.537 | 41.085 | **1.80x** | **2.78x** |
| `threads/atomic-rmw` | **10.663** | 36.085 | 66.127 | **3.38x** | **6.20x** |
| `threads/notify-empty` | **7.177** | 31.158 | 51.440 | **4.34x** | **7.17x** |
| `threads/wait-mismatch` | **9.610** | 47.963 | 77.580 | **4.99x** | **8.07x** |
| `threads/wait-timeout` | **8.887** | 44.373 | 70.880 | **4.99x** | **7.98x** |
| `apps/sha256-clang` | **8,363.464** | 25,158.610 | 27,695.333 | **3.01x** | **3.31x** |
| `apps/sha256-rust` | **8,043.193** | 23,923.421 | 27,184.652 | **2.97x** | **3.38x** |
| **Summary (22 workloads)** | **22/22 wins** | **Geomean 3.34x** | **Geomean 4.57x** | — | — |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload geometric mean)**: **2.93x faster than Go `wasmvm`**, **3.10x faster than LLGo `-O3`** (`apps/sha256-clang`: `283 µs` vs Go `1,565 µs` / LLGo `2,713 µs`; `apps/sha256-rust`: `289 µs` vs Go `1,231 µs` / LLGo `3,522 µs`).
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **1.88M – 2.53M req/s** (`395 – 531 ns/req`)
  - **65,536 B payload**: **200.6K – 271.7K req/s** (`3.68 – 4.98 µs/req`, `13.1 – 17.8 GB/s`)
  - *(Note: `bench-p3` benchmarks the host-side zero-GC `WasiWorldState.handle_http_echo` + `AsyncByteStream` pipeline rather than a full guest component HTTP server.)*

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 6,880 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run unit & integration tests across every package (verifies live=0 zero Perceus leaks)
for pkg in wasm binary core/validate engine/execute platform/native engine/nativeexec component wasi/preview1 wasi/preview23 vm; do
  taut test "$pkg"
done

# 4. Build the 1.5 MiB native LLVM AOT CLI binary
taut build --backend llvm --opt O2 cmd/wasmvm -o bin/wasmvm
```

### CLI Usage

```bash
# Inspect or validate any Core 2.0 / Core 3.0 / Component Model binary
./bin/wasmvm validate --profile core3 --threads module.wasm
./bin/wasmvm inspect module.wasm

# Run an exported function (auto-selects Verified ARM64 JIT or 3-addr Interpreter)
./bin/wasmvm run --backend auto --export run module.wasm i32:17 i32:1000000

# Run a WASI Preview 1 program with sandboxed preopened directory & env
./bin/wasmvm run --wasi --env "KEY=VAL" --dir "/sandbox=./tmp" --stdin input.txt app.wasm arg1

# Run official JSON spec tests
./bin/wasmvm spectest --threads path/to/script.json

# Benchmark Native JIT or Portable Interpreter
./bin/wasmvm bench --backend native --export run --warmup 5 --samples 9 app.wasm 17 1000000
```

See [`docs/architecture.md`](docs/architecture.md) for the package dependency graph, formal invariants, and JIT optimization pipeline.
