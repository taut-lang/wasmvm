#!/usr/bin/env python3
"""
Cached 4-way 22-workload WebAssembly benchmark comparison:
  - taut-wasmvm (Kova -O3 & LLVM -O3, Verified ARM64 JIT + 3-Address Register-Slot Interpreter)
  - cpunion/wasmvm compiled with Go (Native + Interpreter)
  - cpunion/wasmvm compiled with LLGo -O3 (Native + Interpreter)

Content-addressed cache (`.bench-cache/micro22_cache.json`):
  Reuses previous results automatically whenever runtime binary SHA-256 and workload
  `.wasm` SHA-256 + parameters have not changed. Use `--refresh taut-llvm,taut-kova` or `--force`.
"""
import argparse
import hashlib
import json
import os
import statistics
import subprocess
import sys
import time

SCHEMA_VERSION = 1
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_CACHE = os.path.join(REPO_ROOT, ".bench-cache", "micro22_cache.json")

TAUT_LLVM_BIN = os.path.join(REPO_ROOT, "bin/wasmvm")
TAUT_KOVA_BIN = os.path.join(REPO_ROOT, "bin/wasmvm-kova")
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


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def load_cache(path):
    if os.path.exists(path):
        try:
            return json.load(open(path))
        except Exception:
            pass
    return {"schema_version": SCHEMA_VERSION, "entries": {}}


def save_cache(path, cache):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, indent=2, sort_keys=True)
    os.replace(tmp, path)


def run_one(rid, binp, tier, path, seed, iters, threads, calls):
    if rid.startswith("taut-"):
        cmd = [binp, "bench", "--backend", tier, "--export", "run",
               "--warmup", "5", "--samples", "9", "--calls", str(calls)]
        if threads:
            cmd.append("--threads")
        cmd += [path, str(seed), str(iters)]
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        if p.returncode != 0:
            raise RuntimeError(f"{rid} {tier} {path}: {p.stdout} {p.stderr}")
        d = json.loads(p.stdout.strip())
        return float(d["ns_per_iter"]), int(d["result_u32"]), int(d.get("compile_ns", 0))
    cmd = [binp, "--wasm", path, "--backend", tier,
           "--seed", str(seed), "--iterations", str(iters),
           "--calls", str(calls), "--warmups", "5", "--samples", "9"]
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        raise RuntimeError(f"{rid} {tier} {path}: {p.stdout} {p.stderr}")
    d = json.loads([l for l in p.stdout.strip().splitlines() if l.strip()][-1])
    med = statistics.median(d["warmCallNs"])
    return float(med / (iters * calls)), int(d["result"]), int(d.get("compileNs", 0))


def main():
    ap = argparse.ArgumentParser(description="Cached 4-way 22-workload Wasm benchmark runner")
    ap.add_argument("--cache", default=DEFAULT_CACHE)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--refresh", default="", help="Comma-separated runtimes to refresh (taut-kova,taut-llvm,go,llgo)")
    ap.add_argument("--tier", choices=["native", "interpreter", "all"], default="all")
    ap.add_argument("--only", default="", help="Comma-separated workload names")
    args = ap.parse_args()
    refresh = set(x.strip() for x in args.refresh.split(",") if x.strip())
    only = set(x.strip() for x in args.only.split(",") if x.strip())

    bins = {}
    for rid, p in [("taut-kova", TAUT_KOVA_BIN), ("taut-llvm", TAUT_LLVM_BIN), ("go", GO_BIN), ("llgo", LLGO_BIN)]:
        if os.path.exists(p):
            bins[rid] = (p, sha256_file(p))
    if not bins:
        sys.exit("No benchmark binaries found.")

    cache = load_cache(args.cache)
    tiers = ["native", "interpreter"] if args.tier == "all" else [args.tier]
    rids = list(bins.keys())

    for tier in tiers:
        print(f"\n==================== {tier.upper()} (ns / iter; lower is better) ====================")
        hdr = f"{'Workload':26s} | " + " | ".join(f"{r:>10s}" for r in rids) + " | Parity"
        print(hdr)
        print("-" * len(hdr))
        per_rt = {r: [] for r in rids}
        for name, path, seed, base_iters, threads, calls in WORKLOADS:
            if only and name not in only:
                continue
            iters = 100000 if (tier == "interpreter" and base_iters > 50000) else (2048 if (tier == "interpreter" and base_iters == 8192) else base_iters)
            t_calls = calls if (tier == "native" or calls == 1) else 500
            wsha = sha256_file(path)
            vals = {}
            chks = set()
            for rid in rids:
                binp, bsha = bins[rid]
                ck = hashlib.sha256(f"v{SCHEMA_VERSION}|{rid}|{bsha}|{tier}|{name}|{wsha}|{seed}|{iters}|{t_calls}".encode()).hexdigest()[:24]
                ent = cache["entries"].get(ck)
                if ent and not args.force and rid not in refresh:
                    ns, chk = ent["ns_per_iter"], ent["checksum_u32"]
                else:
                    ns, chk, cns = run_one(rid, binp, tier, path, seed, iters, threads, t_calls)
                    ent = {"ns_per_iter": round(ns, 4), "checksum_u32": chk, "compile_ns": cns, "ts": time.strftime("%Y-%m-%dT%H:%M:%S")}
                    cache["entries"][ck] = ent
                    save_cache(args.cache, cache)
                vals[rid] = ns
                per_rt[rid].append(ns)
                chks.add(chk)
            parity = "EXACT" if len(chks) == 1 else "DIFF!"
            print(f"{name:26s} | " + " | ".join(f"{vals[r]:10.3f}" for r in rids) + f" | {parity}")
        print("-" * len(hdr))
        if "go" in per_rt and "llgo" in per_rt:
            for rid in [r for r in ("taut-kova", "taut-llvm") if r in per_rt]:
                wg = sum(1 for a, b in zip(per_rt[rid], per_rt["go"]) if a < b)
                wl = sum(1 for a, b in zip(per_rt[rid], per_rt["llgo"]) if a < b)
                gmg = statistics.geometric_mean([b / a for a, b in zip(per_rt[rid], per_rt["go"])])
                gml = statistics.geometric_mean([b / a for a, b in zip(per_rt[rid], per_rt["llgo"])])
                print(f"  {rid:10s}: {wg}/{len(per_rt[rid])} vs Go ({gmg:.2f}x) | {wl}/{len(per_rt[rid])} vs LLGo ({gml:.2f}x)")


if __name__ == "__main__":
    main()
