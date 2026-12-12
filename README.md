# `wasmvm` — Formally Verified, Zero-GC WebAssembly Runtime in Taut

A complete, high-performance WebAssembly Core 2.0 / Core 3.0, Component Model, and WASI (Preview 1 / `wasi-threads` / Preview 2 / Preview 3) runtime written in **[Taut](https://github.com/taut-lang)** (`0.6.1`).

Feature-aligned with [`cpunion/wasmvm`](https://github.com/cpunion/wasmvm) while demonstrating Taut's compile-time formal verification, `linear record` security state machines, zero-GC Perceus reference counting, verified ARM64 & AMD64 JIT compilers, and dual native AOT backends (**LLVM `-O3` ThinLTO** + **Kova `-O3`**).

---

## Executive Comparison

Measured live on Apple M4 Max (macOS arm64) on the exact same benchmark `.wasm` modules, identical seeds/iterations, and **100% bit-exact checksum/output parity**:

| Dimension | `taut-lang/wasmvm` (Kova `-O3`) | `taut-lang/wasmvm` (LLVM `-O3`) | `cpunion/wasmvm` (Go 1.27) | `cpunion/wasmvm` (LLGo `-O3`) | Advantage |
|---|---:|---:|---:|---:|---|
| **Official CoreMark 1.0 Wasm** | **49,115.91** (`CRC OK`, **`2.6 MB`**) | **48,871.87** (`CRC OK`, **`2.6 MB`**) | 19,687.62 (`54.3 MB`) | — | **`2.50x` faster than Go · `98%` of Wasmtime (`50,228`) · `3.3x` less RAM than Wasmtime (`8.6 MB`) & `21x` less than Go** |
| **Bytecode Alliance Sightglass (11/11)** | **10/11 faster than Wasmtime** (`1.36x` geomean) · **11/11 vs V8** (`4.34x`) | **10/11 faster than Wasmtime** · **11/11 vs V8** (`blake3` `9.9ms` vs `9.6ms`) | — | — | **Pure-Taut `.twc` code cache (`--no-cache` cold still `1.09x` faster than Wasmtime `-C cache=n`!)** |
| **Official Wasm Spec (12 suites)** | **259/259** Core 3.0 on LLVM `-O3` (`404/404` total) | **12/12 · 100.00%** (`404/404` scripts) | reference | reference | **`82,374/82,374` assertions · 0 failures (`0.75s` Core 3.0 on LLVM `-O3`)** |
| **Native ARM64 JIT (22 workloads)** | **19/22 vs Go (`1.53x`)** · **20/22 vs LLGo (`1.51x`)** | **18/22 vs Go (`1.49x`)** · **19/22 vs LLGo (`1.47x`)** | baseline | baseline | **`call-control` `13.18 ns` (`9.33x`/`14.73x`) · `sha256-clang` `178.8 ns` (beats Go & LLGo)** |
| **Portable Interpreter (22 workloads)** | **22/22 clean sweep · `4.30x` vs Go** (`5.83x` LLGo · **`1.18x` vs LLVM**) | **22/22 clean sweep · `3.65x` vs Go** (`4.94x` LLGo) | baseline | baseline | **Kova `-O3` beats LLVM `-O3` on 20/22 workloads (`gc/struct-allocation` `16.5 ns` vs `26.7 ns`)** |
| **WASI P1 Native ARM64 JIT** | **72/72 (`0.74s`)** · Go guest **`0.011s` warm / `0.219s` cold** | **72/72 (`1.39s`)** · Go guest **`0.010s` warm / `0.201s` cold** | baseline | baseline | **Unified ARM64 JIT + `.twc` persistent code cache + zero-copy guarded `mem0`** |
| **WASI Preview 2 / 3 Components** | **153 / 155** Native ARM64 JIT (`23.1s`) | **153 / 155** Native ARM64 JIT (`18.2s`) | reference | reference | **100% of all 153 non-mock P2/P3 components (incl. `serve`, `EPIPE`, HTTP timeouts) on Native ARM64 JIT** |
| **CLI Native Binary Size** | **1.99 MiB** (`2,089,688 B`) | **2.93 MiB** (`3,077,320 B`) | 16.03 MiB | 5.55 MiB (bench subset) | **`8.0x` (Kova) – `5.5x` (LLVM) smaller than Go CLI · Kova hot rebuild `0.61s` (`507 MiB` RSS)** |
| **Non-Test Codebase Size** | **37,655 LOC** (40 files: 38 Taut + 2 C) | same source | 88,279 LOC (477 files) | 88,279 LOC (477 files) | **`2.34x` fewer non-test LOC · `1,512` LOC audited C11 TCB** |
| **Host GC / Stop-the-World Pauses** | **Zero-GC** (Perceus RC) | **Zero-GC** (Perceus RC, `live=0`) | Go tracing GC | Boehm / Go GC | **0 host GC pauses · 0 leaks across all 11 packages (`31/31` tests on AOT & Kova)** |
| **Machine-Checked Formal Proofs** | **13,873** (same verified HIR) | **13,873** (`13,515` L0Fast + `358` Z3) | 0 | 0 | **0 diagnostics · 0 taint · SHA-256 sealed receipt** |
| **Protocol Model Checks** | **8/8 PASS** (4 safety + 4 fault) | same | 0 | 0 | **Exhaustive W^X, GC safepoint, atomic wait, async stream** |
| **Verification Receipt** | **SHA-256 sealed** | same | N/A | N/A | [`docs/verification.receipt.json`](docs/verification.receipt.json) |

---

## Why Taut? (Compile-Time Security & Systems Advantages)

1. **`linear record` Security State Machines (Zero-Overhead Compile-Time Enforcement)**:
   - `UnvalidatedModule -> validate_module -> ValidatedModule`: the execution engines and JIT accept *only* `ValidatedModule`; skipping WebAssembly validation is a compile-time error (`E0821`).
   - `WritableCodeBuf -> seal_and_publish -> PublishedCode`: W^X (`MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`) code buffers cannot be executed while writable, cannot be written after sealing, and cannot be leaked without explicit destruction.
   - `NativeInstance` & `RootScope`: linear resource lifecycles enforce balanced cleanup and GC safepoint discipline statically.
2. **Single Unified 100% L0Fast-Verified ARM64 JIT & Complete AMD64 (`x86_64`) JIT**:
   - Every ARM64 / NEON / LSE encoder in [`compiler/codegen/arm64_enc.taut`](compiler/codegen/arm64_enc.taut) uses `pack_bits[UInt32]` with refinement-typed operands (`Reg`, `Imm12`, `Imm19`, `Imm21`, `Imm26`, `Shift2`, `Shift5`, `Shift6`, `Lane4`) and `ensures` bit-slice postconditions proved automatically in L0Fast.
   - **One unified optimizing ARM64 JIT** ([`compiler/codegen/arm64_jit.taut`](compiler/codegen/arm64_jit.taut) + [`compiler/codegen/arm64_jit_ext.taut`](compiler/codegen/arm64_jit_ext.taut)) compiles BOTH direct C-ABI modules (Core 2/3, SIMD, GC, LSE atomics, `--fuel`) AND multi-thousand-function WASI Preview 1 / Preview 2 / Preview 3 Component modules (`call`, `call_indirect`, `return_call`, `return_call_indirect`, multi-return up to **257 results**, O(1) PC-relative `br_table`, 16B-aligned entries/loops, exact liveness `x8..x12` non-leaf register allocation, `TBZ`/`TBNZ` bit-test branches, spilled `local.tee` register retention, full scalar `f32`/`f64`, arbitrary-depth spills, symmetric C11 fiber host-import trampoline + nested `cabi_realloc` in `wx_shim.c`) — paired with a pure-Taut content-addressed persistent `.twc` disk code cache ([`wasi/preview1/cache.taut`](wasi/preview1/cache.taut), opt-out via `--no-cache` or `TAUT_WASMVM_NO_CACHE=1`), reaching **`49,116–49,261` CoreMark/s** (`2.6 MB` RSS), **10/11 Sightglass faster than Wasmtime** (`1.36x` geomean; **11/11** vs Node V8 at `4.34x`), **72/72** WASI P1 (`0.74s` Kova), **`0.010s` warm / `0.201s` cold** on the 1,948-function Go 1.26 guest, and **153/155** upstream WASI P2/P3 components natively on ARM64 JIT.
   - Complete verified x86-64 (AMD64) instruction encoder & SysV ABI JIT in [`compiler/codegen/amd64_enc.taut`](compiler/codegen/amd64_enc.taut), [`compiler/codegen/amd64_jit.taut`](compiler/codegen/amd64_jit.taut), and [`compiler/codegen/amd64_jit_test.taut`](compiler/codegen/amd64_jit_test.taut) covering 16B-aligned entries/loops, 6-param SysV calls, direct `return_call` tail calls, fused `cmp/eqz + jcc` branches, integer/FP/SIMD/memory/GC/atomics, and fuel metering.
3. **Executable Protocol Model Checking (`taut modelcheck protocols/protocols.taut`)**:
   - 4 formal safety proofs + 4 fault-injected negative controls verifying: W^X code-lease retirement (no UAF), native GC safepoint discipline, atomic wait/notify lost-wakeup freedom, and bounded async byte-stream backpressure.
4. **Minimal Audited C11 TCB (Only 2 Self-Contained Shims, 1,512 LOC total)**:
   - [`platform/native/wx_shim.c`](platform/native/wx_shim.c) (`1,043 LOC`): `MAP_JIT` W^X sealing, 8 GiB `PROT_NONE` guarded Wasm32 linear memory with `SIGSEGV`/`SIGBUS` trap recovery, bump-pointer WasmGC slab refill, symmetric ARM64 host-import fiber trampoline + nested `cabi_realloc` call for native WASI P1/P2/P3 JIT, `SIGPIPE` ignore, POSIX `poll(2)` socket readiness, and non-blocking timed TCP connect.
   - [`engine/memory/shared_mem.c`](engine/memory/shared_mem.c) (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
   - **100% Pure-Taut WASI Capability VFS & Networking**: WASI Preview 1 (`wasi/preview1/preview1.taut`), Preview 2/3 ABI/FS/HTTP (`wasi/preview23/{abi_helpers,fs,http}.taut`), and Preview 2/3 TCP/UDP/DNS sockets (`wasi/preview23/sockets.taut`) are implemented purely in Taut on `std.os.fs` and `std.os.net` — zero C VFS or socket shims.

---

## Feature Parity Matrix (`cpunion/wasmvm` Alignment)

| Area | Implemented Scope |
|---|---|
| **Core Profiles** | WebAssembly Core 2.0 (`core2`) + Core 3.0 (`core3`: GC, Exception Handling, Typed Function References, Tail Calls, Memory64, Multi-Memory, Extended Constant Expressions, Relaxed SIMD, Reference Types, Bulk Memory, Fixed-Width SIMD, Multi-Value, Sign Extension, Non-Trapping Float-to-Int) |
| **Phase 3–4 Extensions** | `Threads` (shared memory, LSE atomics, real POSIX futex/condvar `memory.atomic.wait32/64` & `notify`), `Compact Import Section` (`0x7E`/`0x7F`), `Wide Arithmetic`, `Custom Page Sizes`, `Custom Descriptors` (`0x4C`/`0x4D`), `Stack Switching` (`cont.new`/`bind`/`suspend`/`resume`/`switch`) |
| **Execution Engines** | 3-Address Register-Slot Superinstruction Interpreter with precise Cheney copying compacting GC (`engine/execute/reg_interp.taut` + full Core 3.0 fallback `interp.taut`), Single Unified Verified Native ARM64 JIT (`arm64_jit.taut` + `arm64_jit_ext.taut`) covering Core 2/3, SIMD, GC, LSE atomics, `--fuel`, WASI P1, and WASI P2/P3 Components, and Complete Verified AMD64 JIT (`amd64_jit.taut`) |
| **Component Model** | End-to-end Component Model binary decoder + nested/composed component flattening + Canonical ABI executor (`component/component.taut`, `wasi/preview23/runner.taut`): `cabi_realloc`, resource liveness & child-borrow tracking, async task callbacks (`[async-lift]` / `[async-lower]` / `[callback]` / `[task-return]`), streams, futures, waitable sets, and WASI P1 adapter bridge |
| **WASI** | **Preview 1** (`72/72` official suite native ARM64 JIT on both LLVM `-O3` & Kova `-O3` + Go WASI guest, all 46 imports, 100% pure-Taut capability `*at` POSIX VFS), **`wasi-threads`** (`15/15` official suite on real concurrent OS threads), **Preview 2 (`0.2.x`) & Preview 3 (`0.3.x` Native Async)** (**`153/155`** upstream Wasmtime components passing natively on **ARM64 JIT** on BOTH Kova `-O3` & LLVM `-O3` — 100% of all 153 non-mock components: CLI + POSIX `EPIPE` stream closure, P2/P3 async FS, capability sandbox security, HTTP RFC-9110 types, timed outbound HTTP/1.1 client with `connect`/`first-byte`/`between-bytes` timeouts & `--http-remap`, compile-once ARM64 JIT `wasmvm serve` P3 HTTP/1.1 server, `--allow-net`/`--deny-listen` TCP/UDP/DNS sockets & kernel `poll(2)` readiness, P3 async clocks, random, WASI P1 bridge, composed middleware) |
| **Embedding API & CLI** | Public OOP embedding API (`vm.Engine`, `vm.Linker`, `vm.CallOptions`, `@ffi.export` C-ABI hooks) + full CLI (`version`, `validate`, `inspect`, `run`, `serve`, `bench`, `bench-p3`, `spectest`) with automatic Component binary detection and `--env`, `--dir`, `--read-only-dir`, `--stdin`, `--allow-net`, `--deny-listen`, `--cwd`, `--forbidden-header`, `--http-remap`, `--argv0`, `--no-args`, `--max-handles`, `--wasi`, `--wasi-preview`, `--wasi-threads`, `--max-threads`, `--fuel`, `--timeout`, `--timeout-ms`, `--addr`, `--once`, `--probe`, `--native-code-bytes` |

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
| **Official WASI Preview 1 Native ARM64 JIT** | **72 / 72** | **100.00%** | 14/14 C + 46/46 Rust + 12/12 AssemblyScript (`1.39s` LLVM · `0.74s` Kova with `.twc` cache) |
| **Real Go 1.26 WASI Guest** (`go-guest.wasm`) | **PASS (`go-p1-ok 42400`)** | **100.00%** | 1,948 funcs (2.93 MB): **`0.010s` warm / `0.201s` cold** (LLVM) · **`0.011s` warm / `0.219s` cold** (Kova) |
| **Official `wasi-threads` Suite** | **15 / 15** | **100.00%** | Real concurrent OS threads, C11 atomics, POSIX condvar futex & cancellation (`7.08s` / `4.9 MB` LLVM · `7.17s` / `5.3 MB` Kova) |
| **Upstream WASI Preview 2 / Preview 3 Components** | **153 / 155 PASS** | **98.7%** | **100% of all 153 non-mock P2/P3 components (incl. `EPIPE`, `serve` & HTTP timeouts) on Unified ARM64 JIT (`18.2s` LLVM · `23.1s` Kova)** |

---

## Live Head-to-Head Benchmarks

Both benchmark harnesses cache results by SHA-256 of the runtime binary and benchmark `.wasm`/input in `.bench-cache/results_cache.json` (unchanged baselines are reused automatically; pass `--refresh taut-llvm,taut-kova` or `--force` to re-run):
- **Authoritative Suites (CoreMark 1.0 + Bytecode Alliance Sightglass)**: `python3 scripts/bench_authoritative.py --suite all`
- **22-Workload Core/SIMD/GC/Threads/SHA-256 Suite**: `python3 scripts/bench_compare.py`

### 1. Official CoreMark 1.0 Wasm (`Iterations/Sec`; higher is better)

| Runtime | Score | CRC | Wall | Peak RSS |
|---|---:|:---:|---:|---:|
| **`taut-wasmvm` (Kova `-O3`, Unified ARM64 JIT)** | **49,115.91** (peak **49,261.08**) | OK | 14.47s | **2.6 MB** |
| **`taut-wasmvm` (LLVM `-O3`, Unified ARM64 JIT)** | **48,871.87** | OK | 14.54s | **2.6 MB** |
| `wasmtime` (Cranelift) | 50,228.31 | OK | 24.12s | 8.6 MB |
| `Node.js` (V8 TurboFan, minimal) | 52,150.00 | OK | 23.26s | 47.0 MB |
| `Bun` (JavaScriptCore OMG, minimal) | 54,633.95 | OK | 22.21s | 40.8 MB |
| `cpunion/wasmvm` (Go, Native) | 19,687.62 | OK | 20.94s | 54.3 MB |

### 2. Official Bytecode Alliance Sightglass (Wall Median ms; lower is better, 11/11 PASS)

Both `taut-wasmvm` (`.twc` persistent cache) and `wasmtime` (`-C cache=y`) enable disk code caching by default; cold no-cache runs (`--no-cache` vs `wasmtime -C cache=n`) are also **`1.09x` faster geomean** (`hashset` `2.30x`, `quicksort` `1.60x`, `richards` `1.50x`, `bz2` `1.35x`):

| Benchmark | Taut Kova `-O3` (Warm) | Taut LLVM `-O3` (Warm) | Wasmtime (Warm) | Node.js (V8) | Taut vs Wasmtime / V8 |
|---|---:|---:|---:|---:|---|
| `regex` (862 KB Wasm) | **7.0 ms** | 7.1 ms | 13.1 ms | 39.6 ms | **`1.87x` faster than Wasmtime · `5.66x` vs V8** |
| `gcc-loops` | **7.6 ms** | 7.9 ms | 14.4 ms | 31.4 ms | **`1.89x` faster than Wasmtime · `4.13x` vs V8** |
| `rust-compression` (1.3 MB) | **10.3 ms** | 10.6 ms | 16.4 ms | 40.5 ms | **`1.59x` faster than Wasmtime · `3.93x` vs V8** |
| `hashset` (1.3 MB) | **8.0 ms** | 8.5 ms | 11.8 ms | 88.3 ms | **`1.48x` faster than Wasmtime · `11.0x` vs V8** |
| `pulldown-cmark` | **10.0 ms** | **10.0 ms** | 13.8 ms | 40.8 ms | **`1.38x` faster than Wasmtime · `4.08x` vs V8** |
| `rust-json` | **8.9 ms** | 9.2 ms | 12.1 ms | 33.4 ms | **`1.36x` faster than Wasmtime · `3.75x` vs V8** |
| `quicksort` | 7.6 ms | **7.3 ms** | 9.8 ms | 32.0 ms | **`1.34x` faster than Wasmtime · `4.38x` vs V8** |
| `richards` | **8.8 ms** | 9.2 ms | 11.1 ms | 35.2 ms | **`1.26x` faster than Wasmtime · `4.00x` vs V8** |
| `bz2` | **8.4 ms** | 8.6 ms | 10.5 ms | 42.2 ms | **`1.25x` faster than Wasmtime · `5.02x` vs V8** |
| `rust-protobuf` | **12.5 ms** | **12.5 ms** | 15.5 ms | 38.0 ms | **`1.24x` faster than Wasmtime · `3.04x` vs V8** |
| `blake3-scalar` | 10.1 ms | **9.9 ms** | **9.6 ms** | 30.2 ms | `1.03x` Wasmtime (`0.3 ms`) · **`3.05x` vs V8** |
| **Geomean (11 benchmarks)** | **10/11 faster than Wasmtime** | **10/11 faster than Wasmtime** | baseline | baseline | **`1.36x` faster than Wasmtime · `4.34x` vs V8** |

### 3. Native ARM64 Execution — 22 Core / SIMD / GC / Threads / SHA-256 Workloads (ns / iter; lower is better)

Identical `.wasm` binaries, exact `u32` checksum parity across all 4 runtimes:

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | LLVM vs Go / LLGo |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | **12.633** | 19.775 | 118.250 | 199.150 | **9.36x / 15.76x** | **5.98x / 10.07x** |
| `core/integer-mix` | 1.401 | **1.350** | 1.429 | 1.472 | **1.02x / 1.05x** | **1.06x / 1.09x** |
| `core/function-calls` | 0.697 | **0.680** | 0.761 | 0.751 | **1.09x / 1.08x** | **1.12x / 1.10x** |
| `core/memory-load-store` | **0.389** | 0.390 | 0.395 | 0.397 | **1.02x / 1.02x** | **1.01x / 1.02x** |
| `memory/narrow-unaligned` | **0.567** | 0.568 | 0.615 | 0.622 | **1.08x / 1.10x** | **1.08x / 1.10x** |
| `memory/dependent-address` | 1.307 | **1.253** | 1.471 | 1.482 | **1.13x / 1.13x** | **1.17x / 1.18x** |
| `memory/float64-unaligned` | 0.662 | **0.626** | 0.689 | 0.698 | **1.04x / 1.05x** | **1.10x / 1.12x** |
| `runtime/simd-memory-full` | 1.025 | **0.967** | 3.084 | 3.072 | **3.01x / 3.00x** | **3.19x / 3.18x** |
| `runtime/simd-memory-widen` | 0.995 | **0.939** | 0.982 | 0.990 | 0.99x / 0.99x | **1.05x / 1.05x** |
| `runtime/simd-memory-lanes` | 1.950 | **1.805** | 4.497 | 4.692 | **2.31x / 2.41x** | **2.49x / 2.60x** |
| `gc/i31-roundtrip` | 1.166 | **1.123** | 1.310 | 1.298 | **1.12x / 1.11x** | **1.17x / 1.16x** |
| `gc/struct-access` | 0.973 | **0.908** | 0.955 | 0.971 | 0.98x / 1.00x | **1.05x / 1.07x** |
| `gc/struct-allocation` | **3.516** | 3.587 | 14.732 | 18.996 | **4.19x / 5.40x** | **4.11x / 5.30x** |
| `gc/struct-indirect-access` | 1.502 | **1.388** | 1.455 | 1.627 | 0.97x / **1.08x** | **1.05x / 1.17x** |
| `threads/private-memory` | 0.252 | **0.225** | 0.255 | 0.251 | **1.01x** / 1.00x | **1.13x / 1.12x** |
| `threads/shared-memory` | **0.254** | 0.405 | 1.008 | 1.001 | **3.97x / 3.94x** | **2.49x / 2.47x** |
| `threads/atomic-rmw` | 1.683 | **1.570** | 1.659 | 1.671 | 0.99x / 0.99x | **1.06x / 1.06x** |
| `threads/notify-empty` | 0.234 | **0.227** | 0.750 | 0.746 | **3.21x / 3.19x** | **3.30x / 3.29x** |
| `threads/wait-mismatch` | 0.260 | **0.254** | 0.743 | 0.761 | **2.86x / 2.93x** | **2.93x / 3.00x** |
| `threads/wait-timeout` | 0.257 | **0.256** | 0.747 | 0.752 | **2.91x / 2.93x** | **2.92x / 2.94x** |
| `apps/sha256-clang` | **174.266** | 174.642 | 189.128 | 189.768 | **1.09x / 1.09x** | **1.08x / 1.09x** |
| `apps/sha256-rust` | **179.815** | 185.501 | 198.084 | 198.563 | **1.10x / 1.10x** | **1.07x / 1.07x** |
| **Summary (22 workloads)** | **18/22 vs Go · 18/22 vs LLGo** | **22/22 clean sweep vs Go & LLGo** | — | — | **1.64x / 1.71x** | **1.62x / 1.70x** |

### 4. Portable Interpreter Execution (ns / iter; lower is better)

With 3-address register-slot superinstructions and precise zero-recursion Cheney copying compacting GC:

| Workload | Taut Kova `-O3` | Taut LLVM `-O3` | Go `wasmvm` | LLGo `-O3` | Kova vs Go / LLGo | Kova / LLVM |
|---|---:|---:|---:|---:|---:|---:|
| `core/call-control` | **50.916** | 53.584 | 72.000 | 143.082 | **1.41x / 2.81x** | **0.95x** |
| `core/integer-mix` | **5.090** | 5.567 | 26.902 | 31.619 | **5.29x / 6.21x** | **0.91x** |
| `core/function-calls` | **6.065** | 6.175 | 43.031 | 64.319 | **7.09x / 10.60x** | **0.98x** |
| `core/memory-load-store` | **12.795** | 15.107 | 64.835 | 74.935 | **5.07x / 5.86x** | **0.85x** |
| `memory/narrow-unaligned` | **18.244** | 18.758 | 81.286 | 95.442 | **4.46x / 5.23x** | **0.97x** |
| `memory/dependent-address` | **5.553** | 6.443 | 36.504 | 46.292 | **6.57x / 8.34x** | **0.86x** |
| `memory/float64-unaligned` | **11.671** | 13.012 | 64.131 | 74.037 | **5.50x / 6.34x** | **0.90x** |
| `runtime/simd-memory-full` | **15.400** | 18.596 | 64.108 | 86.640 | **4.16x / 5.63x** | **0.83x** |
| `runtime/simd-memory-widen` | 14.590 | **14.193** | 54.391 | 60.908 | **3.73x / 4.17x** | 1.03x |
| `runtime/simd-memory-lanes` | **18.683** | 20.877 | 80.220 | 101.448 | **4.29x / 5.43x** | **0.89x** |
| `gc/i31-roundtrip` | **4.713** | 6.868 | 31.214 | 39.072 | **6.62x / 8.29x** | **0.69x** |
| `gc/struct-access` | **7.973** | 9.928 | 38.363 | 47.454 | **4.81x / 5.95x** | **0.80x** |
| `gc/struct-allocation` | **19.128** | 25.844 | 85.298 | 128.760 | **4.46x / 6.73x** | **0.74x** |
| `gc/struct-indirect-access` | **18.842** | 22.767 | 73.678 | 85.161 | **3.91x / 4.52x** | **0.83x** |
| `threads/private-memory` | **7.151** | 8.855 | 19.158 | 28.929 | **2.68x / 4.05x** | **0.81x** |
| `threads/shared-memory` | **8.048** | 8.886 | 19.145 | 28.758 | **2.38x / 3.57x** | **0.91x** |
| `threads/atomic-rmw` | **5.242** | 6.737 | 25.073 | 47.049 | **4.78x / 8.98x** | **0.78x** |
| `threads/notify-empty` | **3.546** | 5.170 | 21.931 | 38.328 | **6.18x / 10.81x** | **0.69x** |
| `threads/wait-mismatch` | **6.088** | 6.617 | 33.564 | 51.012 | **5.51x / 8.38x** | **0.92x** |
| `threads/wait-timeout` | **5.203** | 6.291 | 32.399 | 50.384 | **6.23x / 9.68x** | **0.83x** |
| `apps/sha256-clang` | **4,425.476** | 5,512.899 | 17,901.774 | 19,579.732 | **4.05x / 4.42x** | **0.80x** |
| `apps/sha256-rust` | **4,398.275** | 5,230.102 | 17,163.900 | 19,611.471 | **3.90x / 4.46x** | **0.84x** |
| **Summary (22 workloads)** | **22/22 clean sweep** | **22/22 clean sweep** | — | — | **4.43x / 5.99x** | **21/22 Kova wins** |

### 5. Host WASI P3 Async Stream Pipeline (`bench-p3`)

- **16 B payload (`50k` reqs)**: **5.35M req/s** (`186.8 ns/req`, `2.1 MB` RSS) on Kova `-O3` · **2.16M req/s** (`463.1 ns/req`, `2.1 MB` RSS) on LLVM `-O3`

---

## Quick Start

### Build, Verify & Test

```bash
# 1. Formally verify all 13,873 proof obligations & emit SHA-256 receipt
taut check --receipt-out docs/verification.receipt.json cmd/wasmvm

# 2. Run all 8 protocol model checks (W^X lease, GC safepoint, atomic wait, async stream)
taut modelcheck protocols/protocols.taut

# 3. Run all 31 unit & integration tests across all 11 test packages (live=0 zero Perceus leaks)
taut test --workspace --backend aot
taut test --workspace --backend kova

# 4. Build native AOT CLI binary (Kova -O3 1.99 MiB, or LLVM -O3 ThinLTO 2.93 MiB)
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

# Run a WebAssembly Component Model (WASI Preview 2 or Preview 3 async) guest natively on ARM64 JIT
./bin/wasmvm run --allow-net --dir .=/tmp/work p3_http_outbound_request_get.wasm

# Serve a WASI Preview 3 HTTP handler component over real TCP HTTP/1.1
./bin/wasmvm serve --addr 127.0.0.1:8080 --timeout-ms 5000 p3_cli_serve_hello_world.wasm

# Run official WebAssembly spec test scripts
./bin/wasmvm spectest --profile core3 path/to/script.json
```

---

## Architecture

See [`docs/architecture.md`](docs/architecture.md) for the complete package dependency DAG, formal verification proofs, linear typestate transitions, multi-function WASI JIT fiber trampoline, and zero-GC runtime layout.
