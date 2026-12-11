#!/usr/bin/env python3
"""Build and run the secp256k1 benchmark; print a markdown table. See README.md."""
import os, statistics, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
N = 1000
OPS = ("ecdsa", "schnorr")
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1"}
LIB = os.environ.get("SECP256K1_PREFIX", "/opt/homebrew/opt/secp256k1")

VARIANTS = {
    "C": (
        ["clang", "-O2", f"-I{LIB}/include", f"-L{LIB}/lib", "-lsecp256k1", "-o", OUT / "c", "bench.c"],
        [OUT / "c"],
    ),
    "Rust": (
        ["cargo", "build", "-q", "--release", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs"],
        [OUT / "rs" / "release" / "bench"],
    ),
    "Bun": (None, ["bun", "bench.ts"]),
    "Python": (None, ["uv", "run", "-q", "--python", "3.13", "--with", "coincurve==21.0.0", "python", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def main():
    OUT.mkdir(exist_ok=True)
    if subprocess.run(["bun", "install", "--frozen-lockfile"], cwd=HERE, env=ENV, capture_output=True).returncode != 0:
        sys.exit("bun install failed")
    table, checks = {}, {}
    for name, (build, run) in VARIANTS.items():
        if build:
            b = subprocess.run(build, cwd=HERE, env=ENV, capture_output=True, text=True)
            if b.returncode != 0:
                sys.exit(f"build failed: {name}\n{b.stderr or b.stdout}")
        runs = []
        for _ in range(RUNS):
            r = subprocess.run(run, cwd=HERE, env=ENV, capture_output=True, text=True)
            if r.returncode != 0:
                sys.exit(f"{name} failed:\n{r.stderr or r.stdout}")
            runs.append({op: (float(ms), c) for op, ms, c in (l.split("\t") for l in r.stdout.splitlines() if len(l.split("\t")) == 3)})
            if set(runs[-1]) != set(OPS):
                sys.exit(f"{name}: missing timing or checksum: {runs[-1]}")
        table[name] = {op: statistics.median(run[op][0] for run in runs) for op in OPS}
        checks[name] = tuple(runs[0][op][1] for op in OPS)
        print(f"ran {name}", file=sys.stderr)

    if len(set(checks.values())) != 1:
        sys.exit(f"checksum mismatch: {checks}")
    for op, c in zip(OPS, next(iter(checks.values()))):
        print(f"{op} checksum {c}", file=sys.stderr)

    best = {op: min(t[op] for t in table.values()) or 0.001 for op in OPS}
    print("| variant | ecdsa ms | µs/round | vs fastest | schnorr ms | µs/round | vs fastest |")
    print("|---:|---:|---:|---:|---:|---:|---:|")
    for n, t in table.items():
        e, s = t["ecdsa"], t["schnorr"]
        print(f"| {n} | {e:,.1f} | {e * 1000 / N:,.1f} | {e / best['ecdsa']:.1f}x | {s:,.1f} | {s * 1000 / N:,.1f} | {s / best['schnorr']:.1f}x |")


if __name__ == "__main__":
    main()
