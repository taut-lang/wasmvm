# Architecture & Formal Verification Design

## 1. Layered Package Graph

Every layer has strictly acyclic dependencies and zero host garbage collection (Perceus deterministic reference counting verified at `live=0` across all `11/11` test packages, `29/29` tests on both AOT and Kova):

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
                    ├── platform/native/ Linear W^X `WritableCodeBuf -> PublishedCode` + 1,054 LOC C11 `wx_shim.c` (incl. symmetric WASI fiber trampoline, POSIX `poll(2)` & timed connect)
                    ├── compiler/codegen/ 100% L0Fast-proved ARM64 (`arm64_enc`/`arm64_jit`/`arm64_wasi_jit`) + complete AMD64 (`amd64_enc`/`amd64_jit`) JITs
                    ├── component/       Component Model binary decoder, nested/composed flattening, Canonical ABI, resource tables, `AsyncByteStream`
                    ├── wasi/
                    │     ├── preview1/  46 `wasi_snapshot_preview1` hostcalls + 100% pure-Taut capability `*at` VFS (`std.os.fs`) + native ARM64 WASI JIT runner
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
  - **12,908 machine-checked proofs** (`12,614 L0Fast` + `294 L1-Z3`, `0` diagnostics, `0` taint) across `cmd/wasmvm` and all transitive packages.
  - **100% of ARM64 / NEON / LSE encoders** in `compiler/codegen/arm64_enc.taut` are `pure fn` using `pack_bits[UInt32]` with L0Fast-proved bit-layout `ensures` contracts; verified AMD64 encoders in `compiler/codegen/amd64_enc.taut`.
- **Executable Protocol Model Checking (`protocols/protocols.taut`)**:
  - `CodeLeaseProtocol`: proves W^X code pages are never unmapped while an active execution lease exists; fault-injected negative control catches UAF in 12 states.
  - `GcSafepointProtocol`: proves GC sweeps never run while a native frame is outside a safepoint; negative control catches unsafe sweep in 12 states.
  - `AtomicWaitProtocol`: proves `memory.atomic.wait` + `notify` cannot drop wakeups under atomic check-and-park ordering; negative control catches lost wakeup in 4 states.
  - `AsyncStreamProtocol`: proves WASI P3 `AsyncByteStream` respects bounded capacity under backpressure; negative control catches buffer overflow in 9 states.
- **Minimal C11 TCB (`1,523 LOC` total across 2 shims)**:
  - `platform/native/wx_shim.c` (`1,054 LOC`): isolated behind `@ffi.c_src` in `platform/native`. Provides `mmap(MAP_JIT)` W^X publishing, 8 GiB guarded memory allocation with `sigsetjmp`/`SIGSEGV`/`SIGBUS` trap conversion, `BL` dispatch trampoline, bump-pointer WasmGC slab allocation, symmetric ARM64 host-import fiber switching + nested `cabi_realloc` callback (`taut_wasm_wasi_*`) for native WASI P1/P2/P3 JIT hostcalls, `SIGPIPE` ignore, POSIX `poll(2)` readability checks, and non-blocking timed TCP connect.
  - `engine/memory/shared_mem.c` (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
  - All WASI capability VFS operations (`openat`, `fstatat`, `symlinkat`, `readlinkat`, `linkat`, `unlinkat`, `mkdirat`, `renameat`, `utimensat`, `ftruncate`, `readdir_fd`) and WASI P2/P3 TCP/UDP/DNS/HTTP/1.1 networking are implemented 100% in pure Taut via `std.os.fs` and `std.os.net` (zero C VFS or socket shims).

---

## 4. Performance Engineering Highlights

### Verified Native ARM64 JIT (`compiler/codegen/arm64_jit.taut`)
- **8 GiB Hardware-Guarded Wasm32 Memory**: eliminates software bounds checks for standard 64 KiB page memories; compiles memory loads/stores to 1-instruction `[x19, w_addr, UXTW]` or scaled `[x19, w_idx, UXTW #2]`.
- **Frequency-Sorted Register Allocation & Loop Hoisting**: up to 15 hardware GPR locals (`x20, x22..x28, x8..x12, x6..x7`) + 16 NEON/FP locals (`v16..v31`) in leaf functions; automatically hoists loop-invariant 32-bit constants, 128-bit `v128.const` vectors, and immutable globals into unused callee-saved registers.
- **16-Byte Aligned Hot Loops & Out-of-Line Cold Trap Stubs**: deduplicated trap stubs placed after the function epilogue keep hot loops 100% fall-through (zero taken forward branches on M4's 10-wide frontend).
- **Validated Non-Nullable Reference Elision**: uses Core 3.0 `ValType.ref_ty.nullable` proofs to elide redundant `CBZ` null checks on non-nullable locals, globals, `struct.new`, and array elements.
- **Per-Local Base-Pointer CSE & Sound Private Store-to-Load Forwarding**: caches `x17 = x19 + ZeroExt(w_addr)` across sibling accesses; on non-shared memory (`!is_shared`), preserves exact memory writes while forwarding sub-byte scalar loads (`UBFX`), adjacent 16B+1B NEON vector shifts (`INS + EXT`), 32-bit lane reloads (`DUP.S` / `EXT #13 + INS.S`), and single-word private loop counters.
- **Direct-to-Local & ARM64 Hardware Idiom Fusion**: `REV Wd, Wn` SHA-256 byte-swap, `MADD` fused multiply-add (including direct `MADD + struct.set`), `UBFIZ` masked shift, `VK_SHIFTED` 1-cycle `ADD/EOR/ORR/AND` + `ROR/LSR/LSL`, `ref.i31 + i31.get_u` 1-cycle `AND #0x7FFFFFFF`, inline LSE atomics (`LDADDAL`/`LDSETAL`/`LDEORAL`), and inline 0-waiter `notify` / `LDAR+CMP` `wait32`.

### Multi-Function ARM64 WASI JIT & Symmetric Fiber Trampoline (`compiler/codegen/arm64_wasi_jit.taut`)
- Compiles multi-thousand-function WASI Preview 1 and WASI Preview 2/3 Component core modules into a single contiguous W^X code buffer with direct `BL` intra-module calls, tail-calls (`B`), indirect table dispatch (`call_indirect` with canonical type-id validation), bulk memory (`memory.copy` / `memory.fill`), and live linear-memory growth (`memory.grow`).
- Host WASI imports yield cleanly to the Taut `WasiP1Process` or `ComponentRuntime` via a symmetric ARM64 callee-saved fiber switch (`wx_shim.c`), with synchronous nested `cabi_realloc` support on the paused fiber stack, executing all 46 WASI P1 syscalls and WASI P2/P3 Component Model hostcalls on live guarded memory without copying — achieving **72/72** official WASI P1 tests (`4.5 MB` LLVM / `6.2 MB` Kova RSS), **`0.262s`–`0.276s`** on a real 1,948-function Go guest (`go-guest.wasm`), **`153/155`** upstream WASI P2/P3 components natively on ARM64 JIT (`17.1s`), and **`737–755 req/s`** (`1.32–1.36 ms/req`) on compile-once reusable `wasmvm serve`.

### Complete Verified AMD64 (`x86_64`) JIT (`compiler/codegen/amd64_enc.taut`, `amd64_jit.taut`)
- Full SysV x86-64 code generator with REX/VEX/SSE/SIMD encoders, 8 GiB guarded linear memory, register-cached locals, WasmGC structs/arrays/`i31`, atomic RMW (`LOCK XADD`/`CMPXCHG`), `call`/`call_indirect`, and `--fuel` metering, validated by `amd64_jit_test.taut`.

### 3-Address Register-Slot Superinstruction Interpreter & Precise Cheney GC (`engine/execute/reg_interp.taut`)
- Lowers validated Core 3.0 stack bytecode into compact flat register-addressable instructions (`RegOp`), eliminating operand-stack pushes/pops and boxing overhead.
- Specialized `exec_reg_i32_i32` leaf fast path avoids per-call heap allocations while maintaining Perceus `RC == 1` in-place mutation of hot arrays (`mem0`, `locals`, `gc_hdrs`, `gc_words`).
- Integrated **precise, zero-recursion Cheney copying compacting GC (`gc_compact_roots`)** traces `ValKind.Ref` globals, tables, descriptors, and return handles by `CompKind.Struct`/`CompKind.Array` field metadata, keeping GC heap memory strictly bounded across arbitrary long-running allocations.
- Achieves **22/22 clean sweep** over both Go (`4.47x` Kova / `3.75x` LLVM geomean) and LLGo `-O3` (`6.08x` Kova / `5.10x` LLVM geomean) interpreters — with Kova `-O3` beating LLVM `-O3` on **21/22** workloads (`0.840x` geomean) — while retaining full Core 3.0 fallback (`interp.taut`) with enforced `max_call_depth` and `max_stack_slots` exhaustion guards.
