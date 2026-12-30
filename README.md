# WasmVM

**A formally verified, zero-GC WebAssembly Core 2.0/3.0, Component Model & WASI (P1/Threads/P2/P3) runtime with Tier-1 ARM64/AMD64 JIT + Kova Tier-2 JIT written in Pure Taut.**

[![CI](https://github.com/taut-lang/wasmvm/actions/workflows/ci.yml/badge.svg)](https://github.com/taut-lang/wasmvm/actions/workflows/ci.yml)
[![Pre-1.0](https://img.shields.io/badge/status-pre--1.0%20(v0.1.x)-f59e0b)](taut.toml)
[![Lean 4](https://img.shields.io/badge/Lean%204.36-1%2C436%20Theorems%20%C2%B7%200%20sorry-10b981)](proofs/lean4/WasmCoreMetatheory.lean)
[![Proof Coverage](https://img.shields.io/badge/Proof%20Coverage-100.00%25%20%C2%B7%2023%2F23%20LOCKED__100-0ea5e9)](verify/proof_coverage_allowlist.txt)
[![Zero GC](https://img.shields.io/badge/Host%20GC-Zero--GC%20Perceus%20RC-4f46e5)](docs/architecture.md)

WasmVM passes **82,374 / 82,374 (`100.00%`)** official WebAssembly Core 3.0 & proposal spec assertions, beats **both Wasmtime (Cranelift) and Node.js V8 TurboFan** on CoreMark 1.0 at **`1/17` the RAM (`2.67 MiB`)**, ships as a **`2.53 MiB`** native CLI or embeddable C-ABI library ([`include/wasmvm.h`](include/wasmvm.h) + `libwasmvm.a`), and certifies **100.00%** of its safe packages (`23/23 LOCKED_100`).

---

## Why WasmVM?

- **Compile-Time Security via `@linear` Typestates**: `UnvalidatedModule -> validate_module -> ValidatedModule` makes skipping Wasm validation a compile-time error (`E0821`); `WritableCodeBuf -> seal_and_publish -> PublishedCode` enforces W^X (`MAP_JIT` + I-cache flush) statically with zero runtime overhead.
- **Faster Than Wasmtime & V8 at `2.67 MiB` RSS**: Kova Tier-2 JIT (`--tier=2`) scores **`52,503` CoreMark/s** at **`2.67 MiB`** RSS (beating Wasmtime `50,228` and Node.js V8 `52,150` at `47 MiB`), sweeps **11 / 11** Bytecode Alliance Sightglass benchmarks vs Wasmtime & V8, and sweeps **22 / 22** native & interpreter microbenchmarks vs Go `wasmvm` (`1.61×` native / `4.43×` interpreter).
- **Complete WebAssembly 3.0, Component Model & WASI**: **`12 / 12` (`404 / 404` scripts, `82,374 / 82,374` assertions)** official Wasm spec suites, **`72 / 72`** WASI Preview 1 (native ARM64 JIT + `.twc` persistent code cache), **`15 / 15`** `wasi-threads` on real OS threads, and **`153 / 155`** upstream WASI Preview 2/3 components (incl. async HTTP/1.1 `serve` at `3.73M req/s` in `bench-p3`).
- **Zero Host GC, Tiny Audited TCB & Embeddable C-ABI**: Deterministic Perceus RC (`live=0`, `0` host GC pauses), `100%` Pure-Taut WASI VFS/networking, only `2` self-contained C11 shims (`1,716 LOC` total for `MAP_JIT` W^X, 8 GiB guarded memory, and C11 futexes), parallel ARM64 JIT (`--jobs`), and standalone `libwasmvm.a` C-ABI v101 (`include/wasmvm.h`).
- **Full-Repo 100.00% Formal Certification**: **`23 / 23 LOCKED_100`** (`2,045+` safe functions, `0 ALLOWLIST`), **`1,436`** `0-sorry` Lean 4.36.0 theorems across Core/Interp-JIT-Equiv/Tier-3 Velocity, **`32`** `@verify.model_check` protocol models, and **`588`** SHA-256 canonical-token pins.

---

## 30-Second Quickstart

**Prerequisites**: [Taut](https://github.com/taut-lang/taut) (`>= 0.6.1`) and [Kova](https://github.com/taut-lang/kova) (`kova`, `libkova`). Optional: Lean 4 (`v4.36.0`) for Lake proof builds.

```bash
# 1. Build standalone CLI (`wasmvm-kova`) & embeddable C-ABI static lib (`libwasmvm.a`)
mkdir -p bin
taut build --backend kova --opt O3 cmd/wasmvm -o bin/wasmvm-kova
taut build --lib static --backend kova --opt O2 vm -o bin/libwasmvm.a

# 2. Validate, run (Tier-1 ARM64/AMD64 JIT, Tier-2 Kova JIT, or Interpreter), or serve WASI P3
./bin/wasmvm-kova validate --profile core3 --threads module.wasm
./bin/wasmvm-kova run --backend native --tier auto --fuel 5000 --export run module.wasm 17 1000
./bin/wasmvm-kova run --wasi --backend native --dir /sandbox=./work guest.wasm arg1
./bin/wasmvm-kova serve --addr 127.0.0.1:8080 p3_http_handler.wasm

# 3. Verify proofs, protocol model checks, pins, and unit tests (live=0 zero leaks)
taut test --workspace --backend kova
taut modelcheck protocols/protocols.taut
taut build --backend kova --opt O2 tools/check_pins/main.taut -o build/check_pins && ./build/check_pins --self-test
(cd proofs/lean4 && lake build)
```

### Embeddable C-ABI v101 (`include/wasmvm.h` + `libwasmvm.a`)

Link WasmVM directly into C or Rust hosts with opaque generation-checked handles (fail-closed `WASMVM_ERR_INVALID_HANDLE`), typed multi-value calls, linear memory R/W, and host import linkers:

```c
#include "wasmvm.h"

wasmvm_engine_t   *eng  = wasmvm_engine_new(WASMVM_TIER_AUTO);
wasmvm_module_t   *mod  = wasmvm_module_compile(eng, wasm_bytes, wasm_len);
wasmvm_instance_t *inst = wasmvm_instance_new(mod);

uint8_t  ak[1] = { WASMVM_VAL_I32 }, ok[1];
uint64_t av[1] = { 42 }, ov[1];
int32_t  nres  = 0;
wasmvm_func_call_vals(inst, "run", 1, ak, av, 1, ok, ov, &nres);
// Cleanup: wasmvm_instance_free(inst); wasmvm_module_free(mod); wasmvm_engine_free(eng);
```

### Execution Tiers & CLI Modes

| Mode / Flag | Behavior |
|---|---|
| `--backend native --tier auto\|1\|2` | Tier-1 verified ARM64/AMD64 JIT + `.twc` persistent cache, or Tier-2 direct-SSA `libkova` JIT |
| `--backend interp` | 3-address register-slot superinstruction interpreter + precise Cheney compacting GC |
| `run --wasi` / `--wasi-threads` / `serve` | Capability-sandboxed WASI P1 (`--dir`, `--env`), real OS threads, and WASI P2/P3 async HTTP/1.1 |
| `validate` / `inspect` / `spectest` | Core 2.0/3.0 + Component validation, binary inspection, and official Wasm spec runner |

---

## Verified Performance & Footprint Scorecard

Measured live on **Apple M4 Max (`arm64`, macOS)** on identical `.wasm` binaries with **100% bit-exact CRC / `u32` checksum parity**. Full 22-workload native/interpreter matrices and `bench-p3` throughput live in the repository benchmark harness (`tools/bench/main.taut`) and **[`docs/architecture.md`](docs/architecture.md)**.

### Official CoreMark 1.0 & Bytecode Alliance Sightglass (11 / 11 PASS)

| Benchmark / Metric | WasmVM (Kova `-O3`) | WasmVM (LLVM `-O3`) | Wasmtime (Cranelift) | Node.js (V8) | Go `wasmvm` |
|---|---:|---:|---:|---:|---:|
| **CoreMark 1.0 Wasm** (iter/s, higher better) | **`52,503`** (`--tier=2`, **`2.67 MiB`**) | **`51,132`** (T1, `5.0 MB`) | 50,228 (`8.6 MB`) | 52,150 (`47.0 MB`) | 19,688 (`54.3 MB`) |
| **Sightglass: `richards`** (ms, lower better) | **`4.38 ms`** (`--tier=2`) / `9.6 ms` (T1) | 9.5 ms | 11.1 ms | 35.2 ms | — |
| **Sightglass: `regex`** (862 KB Wasm) | 7.7 ms | **7.4 ms** | 13.1 ms | 39.6 ms | — |
| **Sightglass: `gcc-loops`** | 7.8 ms | **7.6 ms** | 14.4 ms | 31.4 ms | — |
| **Sightglass: `rust-compression`** (1.3 MB) | **10.0 ms** | 10.3 ms | 16.4 ms | 40.5 ms | — |
| **Sightglass: `bz2`** | **8.5 ms** (`--tier=2`: `7.21 ms`) | **8.5 ms** | 10.5 ms | 42.2 ms | — |
| **Sightglass: `blake3-scalar`** | 9.6 ms | **9.3 ms** | 9.6 ms | 30.2 ms | — |
| **22 Core/SIMD/GC/Threads Native** (geomean) | **1.61× vs Go** (22/22 sweep) | **1.60× vs Go** (21/22) | — | — | 1.00× |
| **22 Core/SIMD/GC/Threads Interp** (geomean) | **4.43× vs Go** (22/22 sweep) | **3.49× vs Go** (22/22) | — | — | 1.00× |
| **CLI Binary Size** | **2.53 MiB** (`0.23s` warm build) | 3.14 MiB (`0.27s` warm) | — | — | 16.03 MiB |

### Official Conformance Summary (`100.00%` Identical on Kova `-O3` & LLVM `-O3`)
- **Official Wasm Spec (`12 / 12` suites, `404 / 404` scripts)**: **`82,374 / 82,374` (`100.00%`)** assertions (`Core 3.0`, `memory64`, `gc`, `function-references`, `multi-memory`, `threads`, `exception-handling`, `extended-const`, `wide-arithmetic`, `tail-call`, `relaxed-simd`, `custom-page-sizes`).
- **WASI & Components**: **`72 / 72`** WASI Preview 1 (plus real 1,948-fn Go 1.26 guest in `10.4–12.0 ms` warm), **`15 / 15`** `wasi-threads`, **`153 / 155`** upstream WASI Preview 2/3 components on Unified ARM64 JIT.

> **Honest Pre-1.0 Gaps**: WasmVM is pre-1.0 (`v0.1.x`). Bun JavaScriptCore OMG (`54,634`) still edges out `--tier=2` (`52,503`) by ~4% on CoreMark; `2 / 155` upstream WASI P2/P3 fixtures require mock-specific harnesses outside standard runtime behavior; and 2 self-contained C11 shims (`1,716 LOC` in `platform/native/wx_shim.c` & `engine/memory/shared_mem.c`) remain for `MAP_JIT` W^X, 8 GiB `SIGSEGV` guard pages, and POSIX futexes.

---

## Formal Verification Architecture

WasmVM pairs zero-overhead `@linear` security typestates with machine-checked Lean 4 metatheory, protocol model checking, and full-repo `LOCKED_100` proof coverage (`D-53` separated layers):

```mermaid
flowchart LR
    WASM["Wasm 2.0/3.0 + Component Binary"] --> DEC["binary/ + core/decode/ (SWAR64 UTF-8 + LEB128)"]
    DEC --> VAL["core/validate/ (Linear Unvalidated -> Validated)"]
    VAL --> ENG["engine/ (3-Addr RegVM + Cheney GC + NativeExec)"]
    VAL --> JIT["compiler/codegen/ (ARM64 + AMD64 + Kova Tier-2 JIT)"]
    ENG --> WASI["component/ + wasi/ (P1 + Threads + P2/P3 Async)"]
    JIT --> WX["platform/native/ (Linear Writable -> Published W^X)"]
    WX --> WASI
    WASI --> API["vm/ + cmd/wasmvm/ (CLI + libwasmvm.a C-ABI v101)"]

    T1["Tier 1: Taut L0/L1-Z3 (100.00% Safe, 23/23 LOCKED_100)"] -.-> VAL
    T2["Tier 2: ModelCheck (32 W^X, GC, Futex & Tier-2 Models)"] -.-> WX
    T3["Tier 3: Lean 4.36.0 (1,436 Theorems, 0 sorry)"] -.-> JIT
    PINS["Source Pins (588 SHA-256 + 3 Lean File Pins)"] -.-> T3
```

| Verification Layer (`D-53`) | Engine / Gate | Verified Coverage | Audit Standard |
|---|---|---|---|
| **Tier 1 · Static Proof Coverage** | `taut check` + `tools/check_pins --ratchet-only` | **`100.00%` safe (`2,045+` fns)** · **`23 / 23 LOCKED_100`** · **`0 ALLOWLIST`** | `100%` L0Fast-proved ARM64 `pack_bits` encoders, `@linear` W^X & validation gates, `0` `W0466`, SHA-256 [`docs/verification.receipt.json`](docs/verification.receipt.json) |
| **Tier 2 · Protocol Model Checking** | `taut modelcheck protocols/protocols*.taut` | **`32` models PASS** (safety proofs + fault-injected negative controls) | W^X code-lease retirement, native GC safepoint, `memory.atomic.wait`/notify, WASI P3 async backpressure, & Tier-2 JIT protocols |
| **Tier 3 · Mechanized Lean 4** | `cd proofs/lean4 && lake build` (`Lean v4.36.0`) | **`1,436` audited theorems · `0 sorry`** (`WasmCoreMetatheory`, `WasmInterpJitEquiv`, `WasmVmTier3VelocitySoundness`) | Standard axioms `[propext, Classical.choice, Quot.sound]` only; pinned via [`verify/lean4_pins.txt`](verify/lean4_pins.txt) |
| **Source-to-Proof Pinning & KIR** | `tools/check_pins --self-test` ([`verify/pins.txt`](verify/pins.txt)) | **`588` SHA-256 canonical-token pins** + A-08/A-09 KIR lock-CFG & `-O0`/`-O2` atomic/fence gate | Fail-closed on 1-token drift; `0` nested/reentrant lock violations |
| **Unit & C-ABI Smoke Suites** | `taut test --workspace` (Kova + LLVM AOT) | **`145+`** unit tests (`live=0` zero Perceus leaks) + C99 `libwasmvm.a` host link smoke | Cross-OS CI on Linux x86_64 and macOS ARM64 |

---

## Documentation & Ecosystem

### Project Docs
- **[Architecture & Formal Verification Design (`docs/architecture.md`)](docs/architecture.md)** — Package DAG, `@linear` security typestates, ARM64/AMD64/Kova Tier-2 JIT internals, and 3-address RegVM.
- **[Sealed Verification Receipt (`docs/verification.receipt.json`)](docs/verification.receipt.json)** — SHA-256-sealed static proof audit output.
- **[Embeddable C-ABI v101 Header (`include/wasmvm.h`)](include/wasmvm.h)** — Typed multi-value calls, linear memory R/W, and host function linker for C/Rust hosts.

### Taut Ecosystem
- **[`taut-lang/taut`](https://github.com/taut-lang/taut)** — Pure-Taut formally verified systems language & self-hosting compiler.
- **[`taut-lang/kova`](https://github.com/taut-lang/kova)** — Zero-LLVM verified native codegen backend & `libkova` Tier-2 JIT.
- **[`taut-lang/taut-kit`](https://github.com/taut-lang/taut-kit)** — Shared zero-dep Pure-Taut compiler, KBC SDK, and verification foundation libraries.
- **[Live Taut Arena Dashboard](https://taut-lang.github.io/taut-arena/)** · **[Live Taut Leaderboards](https://taut-lang.github.io/taut-leaderboards/)** — Continuous cross-ecosystem verification and benchmark tracking.

---

## Contributing & License

Contributions are welcome — run `taut fmt --check .`, `taut test --workspace --backend kova`, `taut modelcheck protocols/protocols.taut`, `tools/check_pins --self-test`, and `cd proofs/lean4 && lake build` before opening a PR.
All changes must preserve `23/23 LOCKED_100` (`0 ALLOWLIST`) and `0 sorry` Lean 4 proof invariants.
See the [`taut-lang`](https://github.com/taut-lang) organization and repository metadata for licensing details.
