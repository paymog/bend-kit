#!/usr/bin/env python3
"""Build and run the URL benchmark; print a markdown table. See README.md."""
import os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
OPS = ["parse", "encode"]
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1", "NODE_NO_WARNINGS": "1"}

VARIANTS = {
    "Rust": (
        ["cargo", "build", "-q", "--release", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "cargo"],
        [OUT / "cargo" / "release" / "rs"],
    ),
    "Bun": (None, ["bun", "bench.ts"]),
    "Node": (None, ["node", "bench.ts"]),
    "Python": (None, ["python3", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def main():
    OUT.mkdir(exist_ok=True)
    table, checks = {}, {}
    for name, (build, run) in VARIANTS.items():
        if build and subprocess.run(build, cwd=HERE, env=ENV, capture_output=True).returncode != 0:
            sys.exit(f"build failed: {name}")
        table[name], checks[name] = {}, {}
        for op in OPS:
            times = []
            for _ in range(RUNS):
                r = subprocess.run([*run, op], cwd=HERE, env=ENV, capture_output=True, text=True)
                if r.returncode != 0:
                    sys.exit(f"{name} {op} failed:\n{r.stderr}")
                label, ms, checksum = r.stdout.strip().split("\t")
                if label != op or checks[name].setdefault(op, checksum) != checksum:
                    sys.exit(f"{name} {op}: inconsistent result: {r.stdout}")
                times.append(float(ms))
            table[name][op] = min(times)
        print(f"ran {name}", file=sys.stderr)

    for op in OPS:
        seen = {checks[n][op] for n in checks if op in checks[n]}
        if len(seen) != 1:
            sys.exit(f"checksum mismatch in {op}: {[(n, checks[n].get(op)) for n in checks]}")
        print(f"{op} checksum {seen.pop()}", file=sys.stderr)

    names = list(table)
    print("| op | " + " | ".join(names) + " |")
    print("|---|" + "---:|" * len(names))
    for op in OPS:
        best = min(t[op] for t in table.values() if op in t)
        cells = [f"{table[n][op]:,.1f} ({table[n][op] / best:.1f}x)" if op in table[n] else "n/a" for n in names]
        print(f"| {op} | " + " | ".join(cells) + " |")


if __name__ == "__main__":
    main()
