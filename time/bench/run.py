#!/usr/bin/env python3
"""Build and run the time benchmark; print a markdown table. See README.md."""
import os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
OPS = ("format", "parse")
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1", "NODE_NO_WARNINGS": "1"}

VARIANTS = {
    "C": (["cc", "-O2", "-o", OUT / "c", "bench.c"], [OUT / "c"]),
    "Rust": (
        ["cargo", "build", "-q", "--release", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs"],
        [OUT / "rs" / "release" / "bench"],
    ),
    "Bun": (None, ["bun", "bench.ts"]),
    "Node": (None, ["node", "--no-warnings", "--experimental-strip-types", "bench.ts"]),
    "Python": (None, ["python3", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def main():
    OUT.mkdir(exist_ok=True)
    checks = {op: set() for op in OPS}
    print("| variant | format ms | parse ms |")
    print("|---:|---:|---:|")
    for name, (build, run) in VARIANTS.items():
        if build:
            subprocess.run(build, cwd=HERE, env=ENV, check=True)
        row = [name]
        for op in OPS:
            times = []
            for _ in range(RUNS):
                out = subprocess.check_output([*run, op], cwd=HERE, env=ENV, text=True)
                ms, checksum = out.strip().split("\t")
                times.append(float(ms))
                checks[op].add(checksum)
            if len(checks[op]) != 1:
                sys.exit(f"{name} {op} checksum mismatch: {checks[op]}")
            row.append(f"{min(times):.3f}")
        print("| " + " | ".join(row) + " |")
    for op in OPS:
        print(f"{op} checksum {checks[op].pop()}", file=sys.stderr)


if __name__ == "__main__":
    main()
