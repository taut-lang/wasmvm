# Architecture & Formal Verification Design

## 1. Layered Package Graph

Every layer has strictly acyclic dependencies and zero host garbage collection (Perceus deterministic reference counting verified at `live=0` across all `11/11` test packages, `33/33` tests on both AOT and Kova):

```text
wasm/              Core types, FeatureSet closure, Limits invariants, TrapCode, WasmError
  └── binary/      Bounds-checked LEB128/UTF-8 Reader + section framing
        └── core/
              ├── module/    RawModule, UnvalidatedModule (linear), ValidatedModule, opcodes
              ├── decode/    Core 2/3 + Threads + Compact Imports + Wide Arith + Custom Page Sizes + Custom Descriptors + Stack Switching
              └── validate/  Linear gate: consume(UnvalidatedModule) -> Result[ValidatedModule, WasmError]
                    ├── engine/
                    │     ├── numeric/   IEEE-754 canonical NaN, bit-exact i32/i64/f32/f64 ops
                    │     ├── simd/      236 Fixed-Width + Relaxed SIMD 128-bit ops
                    │     ├── heap/      GC structs, arrays, i31ref, exception objects, subtyping
                    │     ├── state/     Store, Instance, linear memories, tables, globals, LinkImports
                    │     ├── execute/   3-address Register-Slot superinstruction VM + Cheney compacting GC (`reg_interp.taut`) + full Core 3.0 interpreter (`interp.taut`)
                    │     └── nativeexec/ Native ARM64 execution driver, trap recovery, WasmGC slab runtime
                    ├── platform/native/ Linear W^X `WritableCodeBuf -> PublishedCode` + 1,247 LOC C11 `wx_shim.c` (incl. symmetric WASI fiber trampoline, dynamic `dlopen` `libkova` loader, POSIX `poll(2)` & timed connect)
                    ├── compiler/codegen/ Single Unified 100% L0Fast-proved ARM64 JIT (`arm64_enc`/`arm64_jit`/`arm64_jit_ext`), complete AMD64 (`amd64_enc`/`amd64_jit`) JIT, & Direct-SSA Kova Tier-2 Optimizing JIT (`kova_tier2.taut`)
                    ├── component/       Component Model binary decoder, nested/composed flattening, Canonical ABI, resource tables, `AsyncByteStream`
                    ├── wasi/
                    │     ├── preview1/  46 `wasi_snapshot_preview1` hostcalls + 100% pure-Taut capability `*at` VFS (`std.os.fs`) + native ARM64 WASI JIT runner + `.twc` persistent code cache (`cache.taut`)
                    │     └── preview23/ `wasi-threads` + Preview 2 (`0.2.x`) & Preview 3 (`0.3.x`) async FS/HTTP/1.1/TCP/UDP/DNS (`abi_helpers.taut`, `fs.taut`, `http.taut`, `sockets.taut`, `runner.taut`) + Native ARM64 Component JIT + `serve`
                    └── vm/              Public OOP embedding API (`Engine`, `Linker`, `CompiledModule`, `CallOptions`, C-ABI `@ffi.export`)
                          └── cmd/wasmvm/ Unified CLI + `serve` HTTP/1.1 server + in-process JSON `spectest` runner + `bench` / `bench-p3`

protocols/         8 executable `@verify.model_check` formal models (4 safety proofs + 4 fault-injected controls)
```

---

## 2. Linear Security Gates (`linear record`)

Taut's linear type system (`E0821`) enforces four runtime security invariants at compile time with zero runtime overhead:

1. **Validation Gate (`UnvalidatedModule -> ValidatedModule`)**:
   Decoding returns a `linear record UnvalidatedModule`. Only `validate_module` consumes it and produces `ValidatedModule` (or returns `WasmError`). No interpreter or JIT entrypoint accepts raw decoded bytecode.
2. **W^X Code Publication Gate (`WritableCodeBuf -> PublishedCode`)**:
   JIT emission appends ARM64/AMD64 instructions into `linear record WritableCodeBuf`. Only `seal_and_publish()` consumes the writable buffer, copies into `MAP_JIT` memory, switches `pthread_jit_write_protect_np(1)` (RX), flushes I-cache via `sys_icache_invalidate`, and returns an immutable `PublishedCode` handle.
3. **Native Instance Lifecycle (`NativeInstance`)**:
   Guarded 8 GiB virtual memory reservations (`PROT_NONE` guard regions) and WasmGC slab buffers are owned linearly and released deterministically via `.close()`.
4. **GC Safepoint Scope (`RootScope`)**:
   Enforces balanced root-frame registration/deregistration around host/GC boundaries.

---

## 3. Formal Verification & Minimal TCB

- **Static Proof Surface (`docs/verification.receipt.json`)**:
  - **14,510 machine-checked proofs** (`14,112 L0Fast` + `398 L1-Z3`, `0` diagnostics, `0` taint) across `cmd/wasmvm` and all transitive packages.
  - **100% of ARM64 / NEON / LSE encoders** in `compiler/codegen/arm64_enc.taut` are `pure fn` using `pack_bits[UInt32]` with L0Fast-proved bit-layout `ensures` contracts; verified AMD64 encoders in `compiler/codegen/amd64_enc.taut`.
- **Executable Protocol Model Checking (`protocols/protocols.taut`)**:
  - `CodeLeaseProtocol`: proves W^X code pages are never unmapped while an active execution lease exists; fault-injected negative control catches UAF in 12 states.
  - `GcSafepointProtocol`: proves GC sweeps never run while a native frame is outside a safepoint; negative control catches unsafe sweep in 12 states.
  - `AtomicWaitProtocol`: proves `memory.atomic.wait` + `notify` cannot drop wakeups under atomic check-and-park ordering; negative control catches lost wakeup in 4 states.
  - `AsyncStreamProtocol`: proves WASI P3 `AsyncByteStream` respects bounded capacity under backpressure; negative control catches buffer overflow in 9 states.
- **Minimal C11 TCB (`1,716 LOC` total across 2 shims)**:
  - `platform/native/wx_shim.c` (`1,247 LOC`): isolated behind `@ffi.c_src` in `platform/native`. Provides `mmap(MAP_JIT)` W^X publishing, 8 GiB guarded memory allocation with `sigsetjmp`/`SIGSEGV`/`SIGBUS` trap conversion, `BL` dispatch trampoline, bump-pointer WasmGC slab allocation, symmetric ARM64 host-import fiber switching + nested `cabi_realloc` callback (`taut_wasm_wasi_*`), lazy POSIX `dlopen` `libkova` Tier-2 JIT loader + pinned-register trampoline, `SIGPIPE` ignore, POSIX `poll(2)` readability checks, and non-blocking timed TCP connect.
  - `engine/memory/shared_mem.c` (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
  - All WASI capability VFS operations (`openat`, `fstatat`, `symlinkat`, `readlinkat`, `linkat`, `unlinkat`, `mkdirat`, `renameat`, `utimensat`, `ftruncate`, `readdir_fd`) and WASI P2/P3 TCP/UDP/DNS/HTTP/1.1 networking are implemented 100% in pure Taut via `std.os.fs` and `std.os.net` (zero C VFS or socket shims).

---

## 4. Performance Engineering Highlights

### Single Unified Optimizing ARM64 JIT (`compiler/codegen/arm64_jit.taut` + `arm64_jit_ext.taut`)
- **One Engine for Everything (Zero Redundancy)**: Both direct C-ABI modules (`compile_module_arm64_ex`) and multi-thousand-function WASI Preview 1 / Preview 2 / Preview 3 Component modules (`compile_module_arm64_wasi`) compile through the exact same `compile_func_arm64` register-allocating optimizer and share a single contiguous W^X `PublishedCode` buffer.
- **8 GiB Hardware-Guarded Wasm32 Memory**: eliminates software bounds checks for standard 64 KiB page memories; compiles memory loads/stores to 1-instruction `[x19, w_addr, UXTW]`, scaled `[base, w_idx, UXTW #1/#2/#3]`, or hoisted large-offset base `[x_moff, w_idx, UXTW #sh]`.
- **Loop-Aware 20-GPR Leaf Register Allocation, Non-Leaf Liveness, Zero-Frame Leaves & Loop Hoisting**: up to 20 hardware GPR locals in loop-heavy leaves (`x8..x12, x7..x3, x20, x22..x30`, repurposing `x29`/`x30` safely via `used_cs_regs` since `save_fp_lr == false`, with prologue param-clash stashing while preserving `max_stk_regs = vf.max_stack` on straight-line deep-stack leaves like BLAKE3 for 0 operand-stack spills!) + exact 64-bit backward liveness (`compute_call_crossing_mask`) assigning call-free non-leaf locals to `x8..x12` (up to 13 GPRs in non-leaf functions) + 16 NEON/FP locals (`v16..v31`); spills arbitrary-depth stacks cleanly to SP-safe frame-local `vspill` slots; retains spilled `local.tee` values in stack registers; hoists loop-invariant 32-bit constants, repeated large linear-memory offsets (`x19 + moff`), 128-bit `v128.const` vectors, `f64.const` values, and immutable globals into unused registers.
- **Pure-Taut Direct-SSA Kova Tier-2 Optimizing JIT (`compiler/codegen/kova_tier2.taut`)**: translates validated Wasm into pruned block-parameter `.kbc` v1 SSA IR (`0` `OP_STACK_SLOT`s for Wasm locals, 2 pinned registers `[vmctx, mem0_base]`, `0` relocations, AArch64 `UXTW` + `[base, #disp]` + hoisted large-offset addressing fusion) and invokes `libkova` ABI 700 `kova_jit_compile_kbc_buf` dynamically via `dlopen` across AArch64, x86-64 (SysV/macOS), and RISC-V 64 (`--tier=auto|1|2`, cached in `.twc` v6; **CoreMark 1.0 `52,503` at `2.67 MiB` RSS** — beating Wasmtime & Node.js V8 — and **11/11** Sightglass PASS with `richards` at `4.25 ms`, `bz2` `7.21 ms`, `rust-json` `7.73 ms`, `rust-compression` `8.78 ms`, `sha256-rust` `192.4 ns`).
- **Wave 5 `@mem.no_cow` Zero-CoW Execution & Low-RSS Compilation**: interpreter (`interp.taut`, `reg_interp.taut`) and WASI runners (`wasi/preview1/runner.taut`, `wasi/preview23/runner.taut`) use Wave 5 nested `inout` path projections and `std.mem.take` (0 CoW verified statically & dynamically); scalarized codegen analysis passes and pre-execution drop of `ValidatedModule`/`code_raw` cut Kova cold RSS on the 1,948-function Go 1.26 guest by `-25%` (`197.7 -> 148.1 MiB`).
- **16-Byte Aligned Entries & Hot Loops, Single-Instruction Forward `br_if`/`if`, O(1) `br_table` & Cold Trap Stubs**: every function entry and hot `OP_LOOP` header is 16-byte aligned; forward 0-arity `br_if`/`if` lowers to a single fall-through `B.cond`/`CBZ`/`CBNZ`/`TBZ`/`TBNZ`; `br_table` (`count >= 4`) lowers to an O(1) PC-relative ARM64 jump table (`ADR + LDRSW + ADD + BR`); deduplicated trap stubs placed after the epilogue keep hot loops 100% fall-through.
- **Full Core 3.0 Scalar FP (`f32`/`f64`), Arbitrary-Arity Calls/Multi-Return/Tail-Calls, Persistent `.twc` Code Cache & WASI Fiber Trampoline**: native single/double precision IEEE-754 ops (`FCVTZS`/`FCVTZU` 1-insn `trunc_sat`, 6-insn inline trapping `i32.trunc_*`), unified register ABI (`x0..x7` + `ctx->scratch_buf` for up to 264 params and **257 return values**, direct `BL`/`B` tail-calls, canonical type-checked `call_indirect`/`return_call_indirect`), symmetric C11 fiber yield thunks (`wx_shim.c`) with nested `cabi_realloc` callback, and pure-Taut content-addressed persistent `.twc` disk code cache (`wasi/preview1/cache.taut`, 4-lane 256-bit `read_u64_le` digest, zero relocations, opt-out via `--no-cache` / `TAUT_WASMVM_NO_CACHE=1`) — reaching **`49,116–49,261` CoreMark/s** (`2.6 MB` RSS), **10/11 Sightglass faster than Wasmtime** (`1.36x` geomean; **11/11** vs Node V8 at `4.34x`), **72/72** WASI P1 (`0.74s` Kova), **`0.010s` warm / `0.201s` cold** on the 1,948-function Go 1.26 guest, and **153/155** upstream WASI P2/P3 components natively on ARM64 JIT.
- **Hardware Idiom Fusion & Leaf Inlining**: straight-line scalar & guarded-load leaf inlining (up to 60 insns / 4 locals), negative immediates (`SUB`/`ADD`/`CMN`), 1-cycle 32-bit bitmask immediates (`AND`/`ORR`/`EOR`), `TBZ`/`TBNZ`/`TST` bit-test branches, power-of-2 constant `i32.div/rem` strength reduction, 1-cycle `MOVN`, `MADD`/`MSUB` fused multiply-accumulate, `UBFX`/`UBFIZ` bitfield extract/insert, shifted `SUB`, `REV Wd, Wn` SHA-256 byte-swap, `cmp + [local.tee] + select` (`CMP; CSEL`/`FCSEL` with `WZR` zero-const folding), direct-to-local `load`/`i32`/`i64`/`f32`/`f64` destination fusion, `VK_SHIFTED` shifted ALU/load ops, `ref.i31 + i31.get_u` 1-cycle mask, inline LSE atomics (`LDADDAL`/`LDSETAL`/`LDEORAL`), and inline 0-waiter `notify` / `LDAR+CMP` `wait32`.

### Fast Zero-Boxing Decoder & Validation (`core/decode/expr_decode.taut`, `core/validate/validator.taut`, `binary/reader.taut`)
- Local-cursor `(data, lim, pos)` expression decoding with hot-opcodes-first dispatch and inline 1-byte LEB128 / 2-byte memarg (zero `Result` boxing on >96% of instructions), zero-copy `DataSegment.file_off` slicing, flat scalar tag operand stack (`List[Int]` + lazy `RefType` side pool), single-scalar `ControlFrame` fast paths, `List.filled` branch tables, and `O(1)` swap-remove pending forward-branch patching keep cold decode + validate + compile faster than Wasmtime (`1.09x` cold Sightglass geomean).

### Complete Verified AMD64 (`x86_64`) JIT (`compiler/codegen/amd64_enc.taut`, `amd64_jit.taut`)
- Full SysV x86-64 code generator with REX/SSE2/SIMD encoders, 16-byte aligned function entries and `OP_LOOP` headers, 8 GiB guarded linear memory, register-cached locals, WasmGC structs/arrays/`i31`, atomic RMW (`LOCK XADD`/`CMPXCHG`), 6-param SysV `call`, direct zero-growth `return_call` tail calls, fused `cmp/eqz + br_if/if` branches (`CMP/TEST + Jcc`), and `--fuel` metering, validated by `amd64_jit_test.taut` (`4/4` tests on AOT & Kova).

### 3-Address Register-Slot Superinstruction Interpreter & Precise Cheney GC (`engine/execute/reg_interp.taut`)
- Lowers validated Core 3.0 stack bytecode into compact flat register-addressable instructions (`RegOp`), eliminating operand-stack pushes/pops and boxing overhead.
- Specialized `exec_reg_i32_i32` leaf fast path avoids per-call heap allocations while maintaining Perceus `RC == 1` in-place mutation of hot arrays (`mem0`, `locals`, `gc_hdrs`, `gc_words`).
- Integrated **precise, zero-recursion Cheney copying compacting GC (`gc_compact_roots`)** traces `ValKind.Ref` globals, tables, descriptors, and return handles by `CompKind.Struct`/`CompKind.Array` field metadata, keeping GC heap memory strictly bounded across arbitrary long-running allocations.
- Achieves **22/22 clean sweep** over both Go (`4.47x` Kova / `3.75x` LLVM geomean) and LLGo `-O3` (`6.08x` Kova / `5.10x` LLVM geomean) interpreters — with Kova `-O3` beating LLVM `-O3` on **21/22** workloads (`0.840x` geomean) — while retaining full Core 3.0 fallback (`interp.taut`) with enforced `max_call_depth` and `max_stack_slots` exhaustion guards.
