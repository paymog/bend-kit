#!/usr/bin/env python3
"""Build and run the encoding benchmark; print a markdown table. See README.md."""
import os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
OPS = ["utf8_encode", "utf8_decode", "hex_encode", "hex_decode"]
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1"}
SODIUM = subprocess.check_output(["pkg-config", "--cflags", "--libs", "libsodium"], text=True).split()

# name -> (build argv or None, run argv). Every program prints `op<TAB>ms<TAB>checksum` per op.
VARIANTS = {
    "C": (["clang", "-O2", "bench.c", *SODIUM, "-o", OUT / "c"], [OUT / "c"]),
    "Rust": (
        ["cargo", "rustc", "-q", "--release", "--locked", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs-target",
         "--", "-C", "target-cpu=native"],
        [OUT / "rs-target" / "release" / "bench"],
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
                if r.returncode:
                    sys.exit(f"{name} {op} failed:\n{r.stderr}")
                fields = r.stdout.strip().split("\t")
                if len(fields) != 3 or fields[0] != op or not fields[2]:
                    sys.exit(f"{name} {op}: unexpected result {r.stdout!r}")
                if checks[name].setdefault(op, fields[2]) != fields[2]:
                    sys.exit(f"{name} {op}: checksum changed between runs")
                times.append(float(fields[1]))
            table[name][op] = min(times)
        print(f"ran {name}", file=sys.stderr)

    for op in OPS:
        seen = {checks[n][op] for n in checks}
        if len(seen) != 1:
            sys.exit(f"checksum mismatch in {op}: {[(n, checks[n][op]) for n in checks]}")
        print(f"{op} checksum {seen.pop()}", file=sys.stderr)

    names = list(table)
    print("| op | " + " | ".join(names) + " |")
    print("|---|" + "---:|" * len(names))
    for op in OPS:
        best = min(t[op] for t in table.values())
        cells = [f"{table[n][op]:,.1f} ({table[n][op] / best:.1f}x)" for n in names]
        print(f"| {op} | " + " | ".join(cells) + " |")


main()
