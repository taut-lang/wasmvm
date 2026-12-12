#!/usr/bin/env python3
"""
Authoritative WebAssembly Benchmark Harness (CoreMark 1.0 Wasm + Bytecode Alliance Sightglass).

Features:
  - Content-addressed result caching (`.bench-cache/results_cache.json`):
    Automatically reuses cached results whenever runtime binary SHA-256, flags,
    and benchmark `.wasm`/input SHA-256 are unchanged.
  - Supports `--suite coremark|sightglass|all`, `--refresh <rt1,rt2>`, `--only <b1,b2>`,
    `--runtimes <rt1,rt2>`, `--force`, and `--max-rss-mb <MB>`.
  - Compares `taut-wasmvm` (LLVM -O3 & Kova -O3) against industry runtimes installed on host:
    `wasmtime`, `wasmer`, `wasmedge` (AOT), `wazero`, `node` (V8), `bun` (JSC), `cpunion/wasmvm` (Go).
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import threading
import time
import urllib.request

SCHEMA_VERSION = 1
REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_CACHE_DIR = os.path.join(REPO_ROOT, ".bench-cache")
DEFAULT_CACHE_FILE = os.path.join(DEFAULT_CACHE_DIR, "results_cache.json")
FIXTURES_DIR = os.path.join(DEFAULT_CACHE_DIR, "fixtures")

# Minimal 41-byte Wasm module exporting `(func (export "start")) (func (export "end"))`
# for Sightglass `--preload bench=bench.wasm`.
BENCH_STUB_WASM = bytes([
    0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
    0x03, 0x03, 0x02, 0x00, 0x00,
    0x07, 0x0F, 0x02,
    0x05, 0x73, 0x74, 0x61, 0x72, 0x74, 0x00, 0x00,
    0x03, 0x65, 0x6E, 0x64, 0x00, 0x01,
    0x0A, 0x07, 0x02, 0x02, 0x00, 0x0B, 0x02, 0x00, 0x0B,
])

SIGHTGLASS_BENCHMARKS = [
    ("blake3-scalar",    "default.input",    "benchmark.stdout.expected"),
    ("bz2",              "default.input",    "benchmark.stdout.expected"),
    ("gcc-loops",        "default.input",    "default.stdout.expected"),
    ("hashset",          "default.input",    None),
    ("pulldown-cmark",   "default.input.md", None),
    ("quicksort",        "default.input",    "benchmark.stdout.expected"),
    ("regex",            "default.input",    "benchmark.stdout.expected"),
    ("richards",         "default.input",    None),
    ("rust-compression", "default.input",    "benchmark.stdout.expected"),
    ("rust-json",        "default.input",    "benchmark.stdout.expected"),
    ("rust-protobuf",    "default.input",    "benchmark.stdout.expected"),
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def download_if_missing(url, dst):
    if os.path.exists(dst) and os.path.getsize(dst) > 0:
        return
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "taut-wasmvm-bench/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = r.read()
    with open(dst, "wb") as f:
        f.write(data)


def ensure_fixtures(suite):
    os.makedirs(FIXTURES_DIR, exist_ok=True)
    bench_stub = os.path.join(FIXTURES_DIR, "bench.wasm")
    if not os.path.exists(bench_stub):
        with open(bench_stub, "wb") as f:
            f.write(BENCH_STUB_WASM)

    # Reuse /tmp/wasm_auth_bench downloads if present to avoid redundant downloads
    tmp_src = "/tmp/wasm_auth_bench"
    if suite in ("coremark", "all"):
        for fname in ("coremark.wasm", "coremark-minimal.wasm"):
            dst = os.path.join(FIXTURES_DIR, fname)
            alt = os.path.join(tmp_src, fname)
            if not os.path.exists(dst) and os.path.exists(alt):
                shutil.copy2(alt, dst)
            download_if_missing(f"https://wasm3.github.io/wasm-coremark/{fname}", dst)

    if suite in ("sightglass", "all"):
        sg_dir = os.path.join(FIXTURES_DIR, "sightglass")
        os.makedirs(sg_dir, exist_ok=True)
        for name, inp, exp in SIGHTGLASS_BENCHMARKS:
            bdir = os.path.join(sg_dir, name)
            os.makedirs(bdir, exist_ok=True)
            base = f"https://raw.githubusercontent.com/bytecodealliance/sightglass/main/benchmarks/{name}"
            files = ["benchmark.wasm"] + ([inp] if inp else []) + ([exp] if exp else [])
            for fn in files:
                dst = os.path.join(bdir, fn)
                alt = os.path.join(tmp_src, "sightglass", name, fn)
                if not os.path.exists(dst) and os.path.exists(alt):
                    shutil.copy2(alt, dst)
                download_if_missing(f"{base}/{fn}", dst)


def load_cache(path):
    if os.path.exists(path):
        try:
            with open(path, "r") as f:
                return json.load(f)
        except Exception:
            pass
    return {"schema_version": SCHEMA_VERSION, "entries": {}}


def save_cache(path, cache):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, indent=2, sort_keys=True)
    os.replace(tmp, path)


def run_guarded_cmd(cmd, cwd=None, timeout_s=45, max_rss_mb=1536):
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    state = {"peak_kb": 0, "killed": None, "done": False}

    def monitor():
        while not state["done"] and proc.poll() is None:
            if time.perf_counter() - t0 > timeout_s:
                state["killed"] = f"TIMEOUT({timeout_s}s)"
                try:
                    proc.kill()
                except Exception:
                    pass
                break
            try:
                ps = subprocess.run(["ps", "-o", "rss=", "-p", str(proc.pid)], capture_output=True, text=True, timeout=1)
                rss_kb = sum(int(x) for x in ps.stdout.split() if x.isdigit())
                if rss_kb > state["peak_kb"]:
                    state["peak_kb"] = rss_kb
                if rss_kb > max_rss_mb * 1024:
                    state["killed"] = f"RSS({rss_kb/1024:.0f}MB>{max_rss_mb}MB)"
                    proc.kill()
                    break
            except Exception:
                pass
            time.sleep(0.02)

    mt = threading.Thread(target=monitor, daemon=True)
    mt.start()
    out, err = proc.communicate()
    dt = time.perf_counter() - t0
    state["done"] = True
    mt.join(timeout=0.5)
    return {
        "rc": proc.returncode,
        "elapsed_s": dt,
        "peak_mb": round(state["peak_kb"] / 1024.0, 1),
        "killed": state["killed"],
        "stdout": out.decode("utf-8", errors="replace"),
        "stderr": err.decode("utf-8", errors="replace"),
    }


def detect_runtimes():
    runtimes = {}
    candidates = [
        ("taut-llvm",      os.path.join(REPO_ROOT, "bin/wasmvm")),
        ("taut-kova",      os.path.join(REPO_ROOT, "bin/wasmvm-kova")),
        ("wasmtime",       shutil.which("wasmtime")),
        ("wasmer",         shutil.which("wasmer") or os.path.expanduser("~/.wasmer/bin/wasmer")),
        ("wasmedge",       shutil.which("wasmedge")),
        ("wazero",         shutil.which("wazero") or os.path.expanduser("~/go/bin/wazero")),
        ("node",           shutil.which("node")),
        ("bun",            shutil.which("bun") or os.path.expanduser("~/.bun/bin/bun")),
        ("cpunion-go",     "/tmp/cpunion_wasmvm_cli"),
    ]
    for rid, path in candidates:
        if path and os.path.exists(path):
            real = os.path.realpath(path)
            runtimes[rid] = {
                "path": real,
                "sha256": sha256_file(real),
            }
    return runtimes


def make_cache_key(rid, rt_sha, suite, bench_id, case_sha, extra=""):
    raw = f"v{SCHEMA_VERSION}|{rid}|{rt_sha}|{suite}|{bench_id}|{case_sha}|{extra}"
    return sha256_text(raw)[:24]


def run_coremark_suite(runtimes, cache, args):
    cm_wasi = os.path.join(FIXTURES_DIR, "coremark.wasm")
    cm_min = os.path.join(FIXTURES_DIR, "coremark-minimal.wasm")
    sha_wasi = sha256_file(cm_wasi)
    sha_min = sha256_file(cm_min)

    js_min = os.path.join(FIXTURES_DIR, "run_coremark_minimal.js")
    with open(js_min, "w") as f:
        f.write(
            "const fs = require('fs');\n"
            "const bytes = fs.readFileSync(process.argv[2]);\n"
            "const imports = { env: { clock_ms: () => BigInt(Math.round(performance.now())) } };\n"
            "WebAssembly.instantiate(bytes, imports).then(({instance}) => {\n"
            "  console.log('SCORE=' + instance.exports.run().toFixed(2));\n"
            "});\n"
        )

    # Pre-compile wasmedge AOT (.dylib on macOS, .so on Linux)
    we_aot = None
    if "wasmedge" in runtimes:
        ext = "dylib" if sys.platform == "darwin" else "so"
        we_aot = os.path.join(DEFAULT_CACHE_DIR, f"coremark_wasmedge_{sha_wasi[:10]}.{ext}")
        if not os.path.exists(we_aot):
            subprocess.run(
                [runtimes["wasmedge"]["path"], "compile", "--enable-tail-call", cm_wasi, we_aot],
                capture_output=True, timeout=60,
            )

    specs = [
        ("taut-llvm",  "taut-wasmvm (LLVM -O3, Native JIT)", [None, "run", "--wasi", "--backend=native", cm_wasi], sha_wasi, "wasi"),
        ("taut-kova",  "taut-wasmvm (Kova -O3, Native JIT)", [None, "run", "--wasi", "--backend=native", cm_wasi], sha_wasi, "wasi"),
        ("wasmtime",   "wasmtime (Cranelift)",               [None, cm_wasi], sha_wasi, "wasi"),
        ("wasmedge",   "wasmedge (LLVM AOT)",                [None, "--enable-tail-call", we_aot] if we_aot else None, sha_wasi, "wasi-aot"),
        ("cpunion-go", "cpunion/wasmvm (Go, Native)",        [None, "run", "--profile=core3", "--wasi", "--backend=native", cm_wasi], sha_wasi, "wasi"),
        ("node",       "Node.js (V8 TurboFan, minimal)",     [None, js_min, cm_min], sha_min, "minimal"),
        ("bun",        "Bun (JavaScriptCore OMG, minimal)",  [None, js_min, cm_min], sha_min, "minimal"),
    ]

    print("\n================ OFFICIAL COREMARK 1.0 WASM (Iterations/Sec; HIGHER is better) ================")
    print(f"{'Runtime':38s} | {'Score':>11s} | {'CRC':>4s} | {'Wall':>6s} | {'RSS':>7s} | Source")
    print("-" * 92)
    results = {}
    for rid, label, cmd_tpl, csha, flavor in specs:
        if rid not in runtimes or cmd_tpl is None:
            continue
        if args.runtimes and rid not in args.runtimes:
            continue
        ck = make_cache_key(rid, runtimes[rid]["sha256"], "coremark", "coremark-1.0", csha, flavor)
        refresh = args.force or (rid in args.refresh)
        entry = cache["entries"].get(ck)
        if entry and entry.get("ok") and not refresh:
            src = "CACHED"
        else:
            cmd = [runtimes[rid]["path"]] + cmd_tpl[1:]
            r = run_guarded_cmd(cmd, timeout_s=45, max_rss_mb=args.max_rss_mb)
            txt = r["stdout"] + "\n" + r["stderr"]
            m = re.search(r"CoreMark 1\.0\s*:\s*([0-9.]+)", txt) or re.search(r"Iterations/Sec\s*:\s*([0-9.]+)", txt) or re.search(r"SCORE=([0-9.]+)", txt)
            score = float(m.group(1)) if m else None
            crc_ok = ("Correct operation validated" in txt) or (flavor == "minimal" and score is not None and r["rc"] == 0)
            entry = {
                "ok": (r["rc"] == 0 and score is not None and crc_ok),
                "runtime": rid, "label": label, "suite": "coremark", "bench": "coremark-1.0",
                "score": round(score, 2) if score is not None else None,
                "crc_ok": crc_ok, "wall_s": round(r["elapsed_s"], 2), "peak_mb": r["peak_mb"],
                "rc": r["rc"], "err": (r["stderr"] or r["stdout"])[:180].replace("\n", " | ") if r["rc"] != 0 else "",
                "ts": time.strftime("%Y-%m-%dT%H:%M:%S"),
            }
            cache["entries"][ck] = entry
            save_cache(args.cache, cache)
            src = "FRESH"
        results[rid] = entry
        sc_str = f"{entry['score']:,.2f}" if entry.get("score") is not None else "FAIL"
        print(f"{label:38s} | {sc_str:>11s} | {'OK' if entry['crc_ok'] else 'ERR':>4s} | {entry['wall_s']:5.2f}s | {entry['peak_mb']:5.1f}MB | {src}")
    return results


def run_sightglass_suite(runtimes, cache, args):
    sg_dir = os.path.join(FIXTURES_DIR, "sightglass")
    bench_stub = os.path.join(FIXTURES_DIR, "bench.wasm")

    # Node.js WASI runner for Sightglass (V8 TurboFan reference)
    js_sg = os.path.join(FIXTURES_DIR, "run_sightglass_node.mjs")
    with open(js_sg, "w") as f:
        f.write(
            "import fs from 'node:fs';\n"
            "import { WASI } from 'node:wasi';\n"
            "const wasmPath = process.argv[2];\n"
            "const workDir = process.argv[3];\n"
            "const wasi = new WASI({ version: 'preview1', args: ['benchmark.wasm'], preopens: { '.': workDir } });\n"
            "let t0 = 0n, t1 = 0n;\n"
            "const bytes = fs.readFileSync(wasmPath);\n"
            "const mod = await WebAssembly.compile(bytes);\n"
            "const inst = await WebAssembly.instantiate(mod, {\n"
            "  wasi_snapshot_preview1: wasi.wasiImport,\n"
            "  bench: { start() { t0 = process.hrtime.bigint(); }, end() { t1 = process.hrtime.bigint(); } },\n"
            "});\n"
            "wasi.start(inst);\n"
        )

    rt_order = ["taut-llvm", "taut-kova", "wasmtime", "node"]
    rt_order = [r for r in rt_order if r in runtimes and (not args.runtimes or r in args.runtimes)]

    print("\n================ BYTECODE ALLIANCE SIGHTGLASS (Wall Median ms; LOWER is better) ================")
    hdr = f"{'Benchmark':18s} | " + " | ".join(f"{r:>12s}" for r in rt_order) + " | vs wasmtime"
    print(hdr)
    print("-" * len(hdr))

    all_res = {}
    for name, inp, exp in SIGHTGLASS_BENCHMARKS:
        if args.only and name not in args.only:
            continue
        bdir = os.path.join(sg_dir, name)
        wp = os.path.join(bdir, "benchmark.wasm")
        csha = sha256_file(wp) + (sha256_file(os.path.join(bdir, inp))[:12] if inp else "")
        exp_stdout = open(os.path.join(bdir, exp), "r", errors="replace").read() if (exp and os.path.exists(os.path.join(bdir, exp))) else None
        row = {}
        for rid in rt_order:
            ck = make_cache_key(rid, runtimes[rid]["sha256"], "sightglass", name, csha, f"samples={args.samples}")
            refresh = args.force or (rid in args.refresh)
            entry = cache["entries"].get(ck)
            if entry and entry.get("ok") and not refresh:
                row[rid] = entry
                continue
            if rid in ("taut-llvm", "taut-kova"):
                cmd = [runtimes[rid]["path"], "run", "--wasi", "--backend=native", f"--dir=.={bdir}", wp]
            elif rid == "wasmtime":
                cmd = [runtimes[rid]["path"], "--preload", f"bench={bench_stub}", f"--dir={bdir}::.", wp]
            elif rid == "node":
                cmd = [runtimes[rid]["path"], "--no-warnings", js_sg, wp, bdir]
            else:
                continue
            # 1 warmup + args.samples timed runs (median)
            times_ms = []
            peak_mb = 0.0
            ok = True
            err_msg = ""
            for si in range(args.samples + 1):
                r = run_guarded_cmd(cmd, cwd=bdir, timeout_s=30, max_rss_mb=args.max_rss_mb)
                if r["peak_mb"] > peak_mb:
                    peak_mb = r["peak_mb"]
                if r["rc"] != 0 or r["killed"] is not None:
                    ok = False
                    err_msg = f"rc={r['rc']} k={r['killed']} {(r['stderr'] or r['stdout'])[:120]}"
                    break
                if si == 0 and exp_stdout is not None and r["stdout"].strip() != exp_stdout.strip():
                    # Note: some benchmarks print minor progress on stderr; check stdout match
                    ok = False
                    err_msg = f"stdout mismatch: got {r['stdout'][:60]!r}"
                    break
                if si > 0:
                    times_ms.append(r["elapsed_s"] * 1000.0)
            entry = {
                "ok": ok, "runtime": rid, "suite": "sightglass", "bench": name,
                "median_ms": round(statistics.median(times_ms), 2) if (ok and times_ms) else None,
                "peak_mb": peak_mb, "err": err_msg,
                "ts": time.strftime("%Y-%m-%dT%H:%M:%S"),
            }
            cache["entries"][ck] = entry
            save_cache(args.cache, cache)
            row[rid] = entry
        all_res[name] = row
        cells = []
        for rid in rt_order:
            e = row[rid]
            cells.append(f"{e['median_ms']:9.1f} ms" if e.get("ok") else f"{'FAIL':>12s}")
        ratio_s = "—"
        if row.get("taut-llvm", {}).get("ok") and row.get("wasmtime", {}).get("ok"):
            ratio_s = f"{row['taut-llvm']['median_ms'] / row['wasmtime']['median_ms']:.2f}x (LLVM)"
        print(f"{name:18s} | " + " | ".join(cells) + f" | {ratio_s}")
    return all_res


def main():
    ap = argparse.ArgumentParser(description="Authoritative cached WebAssembly benchmark runner")
    ap.add_argument("--suite", choices=["coremark", "sightglass", "all"], default="all")
    ap.add_argument("--cache", default=DEFAULT_CACHE_FILE)
    ap.add_argument("--force", action="store_true", help="Ignore cached results and re-run everything")
    ap.add_argument("--refresh", default="", help="Comma-separated runtime IDs to refresh (e.g. taut-llvm,taut-kova)")
    ap.add_argument("--runtimes", default="", help="Comma-separated runtime IDs to run")
    ap.add_argument("--only", default="", help="Comma-separated Sightglass benchmark names")
    ap.add_argument("--samples", type=int, default=3, help="Timed samples per Sightglass benchmark (default: 3)")
    ap.add_argument("--max-rss-mb", type=int, default=1536, help="Max RSS guard per process in MB")
    args = ap.parse_args()
    args.refresh = set(x.strip() for x in args.refresh.split(",") if x.strip())
    args.runtimes = set(x.strip() for x in args.runtimes.split(",") if x.strip())
    args.only = set(x.strip() for x in args.only.split(",") if x.strip())

    ensure_fixtures(args.suite)
    runtimes = detect_runtimes()
    print("Detected runtimes:", ", ".join(f"{k}({v['sha256'][:8]})" for k, v in runtimes.items()))
    cache = load_cache(args.cache)

    if args.suite in ("coremark", "all"):
        run_coremark_suite(runtimes, cache, args)
    if args.suite in ("sightglass", "all"):
        run_sightglass_suite(runtimes, cache, args)


if __name__ == "__main__":
    main()
