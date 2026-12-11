#!/usr/bin/env python3
"""
Live head-to-head benchmark suite comparing:
  - taut-wasmvm (Taut 0.5.0, Verified ARM64 JIT + 3-Address Register-Slot Interpreter)
  - cpunion/wasmvm compiled with Go (Native + Interpreter)
  - cpunion/wasmvm compiled with LLGo -O3 (Native + Interpreter)
All run on the exact same machine, exact same .wasm binaries, exact same seed & iteration counts,
verifying 100% identical u32 checksums across all runtimes!
"""
import json
import os
import statistics
import subprocess
import sys

TAUT_BIN = "/Users/lijie/source/taut-lang/wasmvm/bin/wasmvm"
GO_BIN = "/tmp/bench_all_go"
LLGO_BIN = "/tmp/bench_all_llgo"
R = "/Users/lijie/source/goplus/wasmvm/benchmarks"

WORKLOADS = [
    ("core/call-control",         f"{R}/embedded/fixtures/call-control.wasm",          17, 1,       False, 5000),
    ("core/integer-mix",          f"{R}/embedded/fixtures/integer-mix.wasm",           17, 1000000, False, 1),
    ("core/function-calls",       f"{R}/embedded/fixtures/function-calls.wasm",        17, 1000000, False, 1),
    ("core/memory-load-store",    f"{R}/embedded/fixtures/memory-load-store.wasm",     17, 1000000, False, 1),
    ("memory/narrow-unaligned",   f"{R}/native/memory-fixtures/narrow-unaligned.wasm", 17, 1000000, False, 1),
    ("memory/dependent-address",  f"{R}/native/memory-fixtures/dependent-address.wasm",17, 1000000, False, 1),
    ("memory/float64-unaligned",  f"{R}/native/memory-fixtures/float64-unaligned.wasm",17, 1000000, False, 1),
    ("runtime/simd-memory-full",  f"{R}/native/runtime-fixtures/simd-memory-full.wasm",17, 500000,  False, 1),
    ("runtime/simd-memory-widen", f"{R}/native/runtime-fixtures/simd-memory-widen.wasm",17,500000,  False, 1),
    ("runtime/simd-memory-lanes", f"{R}/native/runtime-fixtures/simd-memory-lanes.wasm",17,500000,  False, 1),
    ("gc/i31-roundtrip",          f"{R}/modern/gc-i31-roundtrip.wasm",                 17, 1000000, False, 1),
    ("gc/struct-access",          f"{R}/modern/gc-struct-access.wasm",                 17, 1000000, False, 1),
    ("gc/struct-allocation",      f"{R}/modern/gc-struct-allocation.wasm",             17, 50000,   False, 1),
    ("gc/struct-indirect-access", f"{R}/modern/gc-struct-indirect-access.wasm",        17, 1000000, False, 1),
    ("threads/private-memory",    f"{R}/modern/threads-private-memory.wasm",           17, 1000000, True,  1),
    ("threads/shared-memory",     f"{R}/modern/threads-shared-memory.wasm",            17, 1000000, True,  1),
    ("threads/atomic-rmw",        f"{R}/modern/threads-atomic-rmw.wasm",               17, 1000000, True,  1),
    ("threads/notify-empty",      f"{R}/modern/threads-notify-empty.wasm",             17, 1000000, True,  1),
    ("threads/wait-mismatch",     f"{R}/modern/threads-wait-mismatch.wasm",            17, 1000000, True,  1),
    ("threads/wait-timeout",      f"{R}/modern/threads-wait-timeout.wasm",             17, 1000000, True,  1),
    ("apps/sha256-clang",         f"{R}/applications/fixtures/sha256-clang.wasm",      17, 8192,    False, 1),
    ("apps/sha256-rust",          f"{R}/applications/fixtures/sha256-rust.wasm",       17, 8192,    False, 1),
]

def run_taut(backend, path, seed, iters, threads, calls):
    cmd = [TAUT_BIN, "bench", "--backend", backend, "--export", "run",
           "--warmup", "5", "--samples", "9", "--calls", str(calls)]
    if threads:
        cmd.append("--threads")
    cmd += [path, str(seed), str(iters)]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"taut {backend} {path}: {p.stdout} {p.stderr}")
    d = json.loads(p.stdout.strip())
    return d["ns_per_iter"], d["result_u32"], d.get("compile_ns", 0)

def run_go_or_llgo(bin_path, backend, path, seed, iters, calls):
    cmd = [bin_path, "--wasm", path, "--backend", backend,
           "--seed", str(seed), "--iterations", str(iters),
           "--calls", str(calls), "--warmups", "5", "--samples", "9"]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"{bin_path} {backend} {path}: {p.stdout} {p.stderr}")
    lines = [l for l in p.stdout.strip().splitlines() if l.strip()]
    d = json.loads(lines[-1])
    warm = d["warmCallNs"]
    med = statistics.median(warm)
    ns_per_iter = med / (iters * calls)
    comp_ns = d.get("compileNs", 0)
    return ns_per_iter, d["result"], comp_ns

def bench_tier(backend):
    print(f"\n==================== {backend.upper()} EXECUTION (ns / iteration; lower is better) ====================")
    print(f"{'Workload':26s} | {'Taut':>9s} | {'Go wasmvm':>10s} | {'LLGo -O3':>10s} | {'vs Go':>7s} | {'vs LLGo':>8s} | Parity")
    print("-" * 90)
    ratios_go = []
    ratios_llgo = []
    wins_go = wins_llgo = 0
    rows = []
    for name, path, seed, base_iters, threads, calls in WORKLOADS:
        # Scale down interpreter iterations so all 22 run in ~15s while staying >2ms per sample
        if backend == "interpreter" and base_iters > 50000:
            iters = 100000
        elif backend == "interpreter" and base_iters == 8192:
            iters = 2048
        else:
            iters = base_iters
        t_calls = calls if (backend == "native" or calls == 1) else 500
        t_ns, t_res, t_comp = run_taut(backend, path, seed, iters, threads, t_calls)
        g_ns, g_res, g_comp = run_go_or_llgo(GO_BIN, backend, path, seed, iters, t_calls)
        l_ns, l_res, l_comp = run_go_or_llgo(LLGO_BIN, backend, path, seed, iters, t_calls)
        ok = (t_res == g_res == l_res)
        sp_go = g_ns / t_ns
        sp_llgo = l_ns / t_ns
        ratios_go.append(sp_go)
        ratios_llgo.append(sp_llgo)
        if t_ns < g_ns: wins_go += 1
        if t_ns < l_ns: wins_llgo += 1
        print(f"{name:26s} | {t_ns:9.3f} | {g_ns:10.3f} | {l_ns:10.3f} | {sp_go:6.2f}x | {sp_llgo:7.2f}x | {'EXACT' if ok else 'DIFF'}")
        rows.append({
            "workload": name, "iters": iters, "checksum_u32": t_res,
            "taut_ns": round(t_ns, 4), "go_ns": round(g_ns, 4), "llgo_ns": round(l_ns, 4),
            "taut_compile_ns": t_comp, "go_compile_ns": g_comp, "llgo_compile_ns": l_comp,
            "speedup_vs_go": round(sp_go, 3), "speedup_vs_llgo": round(sp_llgo, 3),
        })
    gm_go = statistics.geometric_mean(ratios_go)
    gm_llgo = statistics.geometric_mean(ratios_llgo)
    print("-" * 90)
    print(f"SUMMARY ({backend}): Beats Go on {wins_go}/{len(WORKLOADS)} (geomean {gm_go:.2f}x) | Beats LLGo -O3 on {wins_llgo}/{len(WORKLOADS)} (geomean {gm_llgo:.2f}x)")
    return rows, gm_go, gm_llgo, wins_go, wins_llgo

if __name__ == "__main__":
    out = {}
    for b in ["native", "interpreter"]:
        rows, gm_go, gm_llgo, wg, wl = bench_tier(b)
        out[b] = {"rows": rows, "geomean_vs_go": round(gm_go, 3), "geomean_vs_llgo": round(gm_llgo, 3), "wins_vs_go": wg, "wins_vs_llgo": wl}
    with open("/tmp/taut_wasmvm_live_bench.json", "w") as f:
        json.dump(out, f, indent=2)
    print("\nSaved full JSON results to /tmp/taut_wasmvm_live_bench.json")
