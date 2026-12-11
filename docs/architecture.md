# Architecture & Formal Verification Design

## 1. Layered Package Graph

Every layer has strictly acyclic dependencies and zero host garbage collection (Perceus deterministic reference counting verified at `live=0` across all test suites):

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
                    │     ├── execute/   3-address Register-Slot superinstruction VM (`reg_interp.taut`) + full Core 3.0 interpreter (`interp.taut`)
                    │     └── nativeexec/ Native ARM64 execution driver, trap recovery, WasmGC slab runtime
                    ├── platform/native/ Linear W^X `WritableCodeBuf -> PublishedCode` + 520 LOC C11 `wx_shim.c`
                    ├── compiler/codegen/ 100% L0Fast-proved `pack_bits[UInt32]` ARM64 encoders + optimizing JIT
                    ├── component/       Component Model binary decoder, Canonical ABI, resource tables, `AsyncByteStream`
                    ├── wasi/
                    │     ├── preview1/  46 `wasi_snapshot_preview1` hostcalls + 100% pure-Taut capability `*at` VFS (`std.os.fs`)
                    │     └── preview23/ `wasi-threads` + Preview 2 (`0.2.x`) + Preview 3 (`0.3.x`) FS/HTTP/Sockets/async streams
                    └── vm/              Public OOP embedding API (`Engine`, `Linker`, `CompiledModule`, `CallOptions`, C-ABI `@ffi.export`)
                          └── cmd/wasmvm/ Unified CLI + in-process JSON `spectest` runner + `bench` / `bench-p3`

protocols/         8 executable `@verify.model_check` formal models (4 safety proofs + 4 fault-injected controls)
```

---

## 2. Linear Security Gates (`linear record`)

Taut's linear type system (`E0821`) enforces four runtime security invariants at compile time with zero runtime overhead:

1. **Validation Gate (`UnvalidatedModule -> ValidatedModule`)**:
   Decoding returns a `linear record UnvalidatedModule`. Only `validate_module` consumes it and produces `ValidatedModule` (or returns `WasmError`). No interpreter or JIT entrypoint accepts raw decoded bytecode.
2. **W^X Code Publication Gate (`WritableCodeBuf -> PublishedCode`)**:
   JIT emission appends ARM64 instructions into `linear record WritableCodeBuf`. Only `seal_and_publish()` consumes the writable buffer, copies into `MAP_JIT` memory, switches `pthread_jit_write_protect_np(1)` (RX), flushes I-cache via `sys_icache_invalidate`, and returns an immutable `PublishedCode` handle.
3. **Native Instance Lifecycle (`NativeInstance`)**:
   Guarded 8 GiB virtual memory reservations (`PROT_NONE` guard regions) and WasmGC slab buffers are owned linearly and released deterministically via `.close()`.
4. **GC Safepoint Scope (`RootScope`)**:
   Enforces balanced root-frame registration/deregistration around host/GC boundaries.

---

## 3. Formal Verification & Minimal TCB

- **Static Proof Surface (`docs/verification.receipt.json`)**:
  - **9,273 machine-checked proofs** (`9,000 L0Fast` + `273 L1-Z3`) across `cmd/wasmvm` and all transitive packages.
  - **1,396 array/list bounds checks statically elided** and **3,640 overflow-free arithmetic operations proved**.
  - **100% of ARM64 / NEON / LSE encoders** in `compiler/codegen/arm64_enc.taut` are `pure fn` using `pack_bits[UInt32]` with L0Fast-proved bit-layout `ensures` contracts.
- **Executable Protocol Model Checking (`protocols/protocols.taut`)**:
  - `CodeLeaseProtocol`: proves W^X code pages are never unmapped while an active execution lease exists; fault-injected negative control catches UAF in 12 states.
  - `GcSafepointProtocol`: proves GC sweeps never run while a native frame is outside a safepoint; negative control catches unsafe sweep in 12 states.
  - `AtomicWaitProtocol`: proves `memory.atomic.wait` + `notify` cannot drop wakeups under atomic check-and-park ordering; negative control catches lost wakeup in 4 states.
  - `AsyncStreamProtocol`: proves WASI P3 `AsyncByteStream` respects bounded capacity under backpressure; negative control catches buffer overflow in 9 states.
- **Minimal C11 TCB (`989 LOC` total across 2 shims)**:
  - `platform/native/wx_shim.c` (`520 LOC`): isolated behind `@ffi.c_src` in `platform/native`. Provides `mmap(MAP_JIT)` W^X publishing, 8 GiB guarded memory allocation with `sigsetjmp`/`SIGSEGV`/`SIGBUS` trap conversion, `BL` dispatch trampoline, and bump-pointer WasmGC slab allocation.
  - `engine/memory/shared_mem.c` (`469 LOC`): C11 `<stdatomic.h>` shared linear memory + POSIX `pthread_cond_timedwait` futex wait-queue and cancellation for real OS-thread `wasi-threads`.
  - All WASI capability VFS operations (`openat`, `fstatat`, `symlinkat`, `readlinkat`, `linkat`, `unlinkat`, `mkdirat`, `renameat`, `utimensat`, `ftruncate`, `readdir_fd`) are implemented 100% in pure Taut via `std.os.fs` (zero C VFS shims).

---

## 4. Performance Engineering Highlights

### Verified Native ARM64 JIT (`compiler/codegen/arm64_jit.taut`)
- **8 GiB Hardware-Guarded Wasm32 Memory**: eliminates software bounds checks for standard 64 KiB page memories; compiles memory loads/stores to 1-instruction `[x19, w_addr, UXTW]` or scaled `[x19, w_idx, UXTW #2]`.
- **Frequency-Sorted Register Allocation & Loop Hoisting**: up to 15 hardware GPR locals (`x20, x22..x28, x8..x12, x6..x7`) + 16 NEON/FP locals (`v16..v31`) in leaf functions; automatically hoists loop-invariant 32-bit constants, 128-bit `v128.const` vectors, and immutable globals into unused callee-saved registers.
- **16-Byte Aligned Hot Loops & Out-of-Line Cold Trap Stubs**: deduplicated trap stubs placed after the function epilogue keep hot loops 100% fall-through (zero taken forward branches on M4's 10-wide frontend).
- **Validated Non-Nullable Reference Elision**: uses Core 3.0 `ValType.ref_ty.nullable` proofs to elide redundant `CBZ` null checks on non-nullable locals, globals, `struct.new`, and array elements.
- **Per-Local Base-Pointer CSE & Sound Private Store-to-Load Forwarding**: caches `x17 = x19 + ZeroExt(w_addr)` across sibling accesses; on non-shared memory (`!is_shared`), preserves exact memory writes while forwarding sub-byte scalar loads (`UBFX`), adjacent 16B+1B NEON vector shifts (`INS + EXT`), 32-bit lane reloads (`DUP.S` / `EXT #13 + INS.S`), and single-word private loop counters.
- **Direct-to-Local & ARM64 Hardware Idiom Fusion**: `REV Wd, Wn` SHA-256 byte-swap, `MADD` fused multiply-add (including direct `MADD + struct.set`), `UBFIZ` masked shift, `VK_SHIFTED` 1-cycle `EOR/ORR/AND` + `ROR/LSR/LSL`, `ref.i31 + i31.get_u` 1-cycle `AND #0x7FFFFFFF`, inline LSE atomics (`LDADDAL`/`LDSETAL`/`LDEORAL`), and inline 0-waiter `notify` / `LDAR+CMP` `wait32`.

### 3-Address Register-Slot Superinstruction Interpreter (`engine/execute/reg_interp.taut`)
- Lowers validated Core 3.0 stack bytecode into compact flat register-addressable instructions (`RegOp`), eliminating operand-stack pushes/pops and boxing overhead.
- Specialized `exec_reg_i32_i32` leaf fast path avoids per-call heap allocations while maintaining Perceus `RC == 1` in-place mutation of hot arrays (`mem0`, `locals`, `gc_hdrs`, `gc_words`).
- Achieves **22/22 clean sweep** over both Go (`3.74x` geomean) and LLGo `-O3` (`5.07x` geomean) interpreters while retaining full Core 3.0 fallback (`interp.taut`) for rare instructions.
