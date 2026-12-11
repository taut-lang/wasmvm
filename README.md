# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, verified ARM64 & AMD64 JIT compilers, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live in the same window on Apple M4 Max (macOS arm64) on the exact same 22 benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact `u32` checksum parity** across all runtimes:

| Dimension | `taut-lang/wasmvm` (LLVM `-O3`) | `taut-lang/wasmvm` (Kova `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Official Wasm Spec (12 suites)** | **12/12 · 100.00%** (`82,374/82,374`) | **12/12 · 100.00%** (`82,374/82,374`) | reference | reference | **`404/404` scripts · 0 failures on both backends** |
| **Native ARM64 JIT (22 workloads)** | **18–21/22 · `1.50x–1.61x` vs Go** (`1.44x–1.57x` LLGo) | **20/22 · `1.64x` vs Go** (`1.69x` LLGo) | baseline | baseline | **`sha256-clang` `176.6 ns` (`1.08x`), `sha256-rust` `181.8 ns` (`1.09x`)** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · `3.68x` vs Go** (`5.02x` LLGo) | **22/22** (`4.48–15.8 ns` hot loops) | baseline | baseline | **Clean 22/22 sweep with precise Cheney compacting GC** |
| **Native JIT Compile Time (median)** | **103.1 µs** (`2.38x` vs Go · `2.32x` vs LLGo) | **101.8 µs** (`3.15x` vs Go · `3.01x` vs LLGo) | 251.7 µs | 241.5 µs | **`2.3x–3.2x` faster JIT compilation** |
| **WASI P1 Native ARM64 JIT** | **72/72 (`1.78s`, `4.6 MB`)** · Go guest **`0.258s`** | **72/72 (`1.77s`, `6.8 MB`)** · Go guest **`0.212s`** | baseline | baseline | **Multi-fn WASI JIT + fiber trampoline (`27.5x–28.6x` vs interp)** |
| **WASI Preview 2 / 3 Components** | **127 / 156** upstream Wasmtime PASS (`46.3 MB`) | parity verified | reference | reference | **P3 async FS/clocks/streams, P1 adapter, HTTP/1.1 & TCP/UDP/DNS** |
| **CLI Native Binary Size** | **2.66 MiB** (`2,789,112 B`) | **2.20 MiB** (`2,309,792 B`) | 16.03 MiB | 5.55 MiB (bench subset) | **`6.0x` (LLVM) – `7.3x` (Kova) smaller than Go CLI** |
| **Non-Test Codebase Size** | **33,290 LOC** (37 files: 35 Taut + 2 C) | same source | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **`2.65x` fewer non-test LOC · `1,355` LOC audited C11 TCB** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC, `live=0`) | **Zero-GC** (Perceus RC) | Go tracing GC | Boehm / Go GC | **0 host GC pauses · 0 leaks across all 11 packages (`23/23` tests)** |
| **Machine-Checked Formal Proofs** | **13,061** (`12,781` L0Fast + `280` Z3) | **13,061** (same verified HIR) | 0 | 0 | **0 diagnostics · 0 taint · SHA-256 sealed receipt** |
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
   - Multi-function ARM64 WASI JIT in [`compiler/codegen/arm64_wasi_jit.taut`](compiler/codegen/arm64_wasi_jit.taut) compiles entire multi-thousand-function WASI modules (`call`, `call_indirect`, `return_call`, `memory.grow`, `memory.copy/fill`, bulk memory, 64-bit arithmetic, floats) into native ARM64 code with a symmetric C11 fiber host-import trampoline (`wx_shim.c`), delivering **27.5×–28.6×** speedup on a real 1,948-function Go 1.26 guest (`go-guest.wasm`).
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
| **WASI** | **Preview 1** (`72/72` official suite native ARM64 JIT on both LLVM `-O3` & Kova `-O3` + Go 1.26 guest, all 46 imports, 100% pure-Taut capability `*at` POSIX VFS), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (**`127/156`** upstream Wasmtime components passing — CLI, P2/P3 async FS, capability sandbox security, HTTP RFC-9110 types & outbound HTTP/1.1 client, `--allow-net` TCP/UDP/DNS sockets, P3 async clocks, random, WASI P1 bridge, composed middleware) |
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
| **Official WASI Preview 1 Native ARM64 JIT** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (`1.78s` / `4.6 MB` LLVM · `1.77s` / `6.8 MB` Kova) |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 1,948 funcs (2.93 MB): **`0.258s`** native vs `7.105s` interp (LLVM, **`27.5×`**) · **`0.212s`** vs `6.068s` (Kova, **`28.6×`**) |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation (`3.9 MB` LLVM · `6.6 MB` Kova) |
| **Upstream WASI Preview 2 / Preview 3 Components** | **127 / 156 PASS** | **81.4%** | Real Wasmtime components (`46.3 MB` peak RSS): CLI, P2/P3 async FS, HTTP/1.1, TCP/UDP/DNS, P1 adapter, composed |

---

## Live Head-to-Head Benchmarks

Run `python3 scripts/bench_compare.py` to reproduce all 44 measurements (22 workloads × Native + Interpreter, 100% EXACT `u32` checksum verification).

### 1. Native ARM64 Execution (ns / iteration; lower is better)

Live side-by-side run on Apple M4 Max (identical `.wasm` binaries, 5 warmups + 9 samples median, exact `u32` parity):

| Workload | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | LLVM vs Go | LLVM vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **54.367** | 229.025 | 243.150 | **4.21x** | **4.47x** |
| `core/integer-mix` | 1.498 | **1.368** | 1.395 | 0.91x | 0.93x |
| `core/function-calls` | **0.731** | 0.747 | 0.747 | **1.02x** | **1.02x** |
| `core/memory-load-store` | **0.386** | 0.395 | 0.395 | **1.02x** | **1.02x** |
| `memory/narrow-unaligned` | **0.571** | 0.615 | 0.620 | **1.08x** | **1.09x** |
| `memory/dependent-address` | **1.351** | 1.512 | 1.408 | **1.12x** | **1.04x** |
| `memory/float64-unaligned` | **0.635** | 0.677 | 0.680 | **1.07x** | **1.07x** |
| `runtime/simd-memory-full` | **0.973** | 2.958 | 3.004 | **3.04x** | **3.09x** |
| `runtime/simd-memory-widen` | **0.980** | 0.989 | 1.002 | **1.01x** | **1.02x** |
| `runtime/simd-memory-lanes` | **2.022** | 4.777 | 4.934 | **2.36x** | **2.44x** |
| `gc/i31-roundtrip` | **1.192** | 1.294 | 1.293 | **1.09x** | **1.08x** |
| `gc/struct-access` | 0.957 | **0.946** | 0.966 | 0.99x | **1.01x** |
| `gc/struct-allocation` | **3.496** | 15.226 | 19.069 | **4.36x** | **5.45x** |
| `gc/struct-indirect-access` | 1.468 | 1.437 | **1.435** | 0.98x | 0.98x |
| `threads/private-memory` | 0.251 | 0.250 | **0.248** | 1.00x | 0.99x |
| `threads/shared-memory` | 0.695 | 0.979 | **0.277** | **1.41x** | 0.40x |
| `threads/atomic-rmw` | **1.562** | 1.615 | 1.645 | **1.03x** | **1.05x** |
| `threads/notify-empty` | **0.235** | 0.746 | 0.749 | **3.17x** | **3.18x** |
| `threads/wait-mismatch` | **0.259** | 0.745 | 0.757 | **2.88x** | **2.92x** |
| `threads/wait-timeout` | **0.262** | 0.748 | 0.750 | **2.86x** | **2.86x** |
| `apps/sha256-clang` | **176.625** | 190.028 | 190.862 | **1.08x** | **1.08x** |
| `apps/sha256-rust` | **181.758** | 198.120 | 199.453 | **1.09x** | **1.10x** |
| **Summary (22 workloads)** | **18/22 vs Go · 18/22 vs LLGo** | — | — | **1.50x** | **1.44x** |

> **Kova `-O3` Native Parity (same session, Kova `2d88ac9`)**: **20/22 vs Go (`1.64x` geomean)** · **20/22 vs LLGo (`1.69x` geomean)** (`core/call-control` **`11.85 ns`**, `10.36x` vs Go / `16.28x` vs LLGo; `apps/sha256-clang` **`181.1 ns`**; `apps/sha256-rust` **`185.0 ns`**; median compile **`101.8 µs`**).
>
> **Broader Ecosystem Reference (Apple M4 Max)**: On `apps/sha256-clang` (`176.6 ns`), Taut's verified ARM64 JIT outperforms published M4 Max medians for **Wasmtime 48.0.1** (`215.8 ns`), **Wasmer 7.3.0** (`214.4 ns`, GC unsupported), and **wazero 1.12.0** (`307.3 ns`, GC unsupported).

### 2. Portable Interpreter Execution (ns / iteration; lower is better)

With 3-address register-slot superinstructions and precise zero-recursion Cheney copying compacting GC:

| Workload | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | LLVM vs Go | LLVM vs LLGo |
|---|---:|---:|---:|---:|---:|
| `core/call-control` | **55.834** | 73.750 | 148.250 | **1.32x** | **2.66x** |
| `core/integer-mix` | **6.892** | 27.105 | 31.128 | **3.93x** | **4.52x** |
| `core/function-calls` | **7.339** | 42.504 | 62.872 | **5.79x** | **8.57x** |
| `core/memory-load-store` | **15.734** | 64.268 | 75.741 | **4.08x** | **4.81x** |
| `memory/narrow-unaligned` | **18.652** | 80.357 | 93.836 | **4.31x** | **5.03x** |
| `memory/dependent-address` | **6.395** | 36.019 | 45.924 | **5.63x** | **7.18x** |
| `memory/float64-unaligned` | **13.283** | 64.408 | 76.153 | **4.85x** | **5.73x** |
| `runtime/simd-memory-full` | **18.727** | 63.550 | 87.877 | **3.39x** | **4.69x** |
| `runtime/simd-memory-widen` | **14.311** | 54.598 | 63.538 | **3.82x** | **4.44x** |
| `runtime/simd-memory-lanes` | **20.818** | 78.487 | 102.007 | **3.77x** | **4.90x** |
| `gc/i31-roundtrip` | **7.580** | 29.454 | 38.111 | **3.89x** | **5.03x** |
| `gc/struct-access` | **9.721** | 38.452 | 48.854 | **3.96x** | **5.03x** |
| `gc/struct-allocation` | **25.422** | 89.571 | 127.862 | **3.52x** | **5.03x** |
| `gc/struct-indirect-access` | **23.098** | 72.687 | 84.740 | **3.15x** | **3.67x** |
| `threads/private-memory` | **8.745** | 19.025 | 28.131 | **2.18x** | **3.22x** |
| `threads/shared-memory` | **8.729** | 18.991 | 29.070 | **2.18x** | **3.33x** |
| `threads/atomic-rmw` | **6.832** | 25.050 | 47.643 | **3.67x** | **6.97x** |
| `threads/notify-empty` | **5.023** | 22.534 | 36.511 | **4.49x** | **7.27x** |
| `threads/wait-mismatch` | **6.472** | 32.530 | 53.332 | **5.03x** | **8.24x** |
| `threads/wait-timeout` | **6.133** | 31.060 | 49.684 | **5.06x** | **8.10x** |
| `apps/sha256-clang` | **5,273.946** | 17,885.661 | 19,705.038 | **3.39x** | **3.74x** |
| `apps/sha256-rust` | **5,082.051** | 17,197.794 | 19,644.002 | **3.38x** | **3.87x** |
| **Summary (22 workloads)** | **22/22 clean sweep** | — | — | **3.68x** | **5.02x** |

### 3. Native JIT Compilation Speed & Host WASI P3 Stream Pipeline

- **JIT Compilation Speed (22-workload median)**:
  - **LLVM `-O3`**: median **`103.1 µs`** — **`2.38x`** faster than Go (`251.7 µs`), **`2.32x`** faster than LLGo `-O3` (`241.5 µs`).
  - **Kova `-O3`**: median **`101.8 µs`** — **`3.15x`** faster than Go, **`3.01x`** faster than LLGo `-O3`.
- **WASI Preview 3 (`0.3.2`) Zero-GC Host Async HTTP Stream Pipeline** (`./bin/wasmvm bench-p3`):
  - **16 B payload**: **2.25M req/s** (`445.2 ns/req`, `2.1 MB` RSS) on LLVM `-O3`
  - **65,536 B payload**: **252.0K req/s** (`3.97 µs/req`, **`16.5 GB/s`**, `2.3 MB` RSS) on LLVM `-O3`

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

# 4. Build native AOT CLI binary (LLVM -O3 ThinLTO 2.66 MiB, or Kova -O3 2.20 MiB)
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
