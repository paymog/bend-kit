#!/usr/bin/env python3
"""Build and run the collections benchmark; print a markdown table. See README.md."""
import os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
OPS = ["omap_put", "omap_get", "hmap_put", "hmap_get", "vec_push", "vec_get", "deque_push", "deque_pop", "heap_push", "heap_pop"]
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1"}

# name -> (build argv or None, run argv). Every program runs N = 2^20.
VARIANTS = {
    "Rust": (["rustc", "-C", "opt-level=3", "-C", "target-cpu=native", "-o", OUT / "rs", "bench.rs"], [OUT / "rs", "20"]),
    "Bun": (["sh", "-c", "npm install -s --prefix out/js js-sdsl@4.4.2 && cp bench.ts out/js/"], ["bun", OUT / "js" / "bench.ts", "20"]),
    "Node": (None, ["node", "--no-warnings", OUT / "js" / "bench.ts", "20"]),
    "Python": (None, ["uv", "run", "-q", "--no-project", "--with", "sortedcontainers==2.4.0", "python3", "bench.py", "20"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def parse(text):
    """-> {op: (ms, checksum)}. Baselines print `op ms chk`; Bend prints `chk op v` and `ms op v`."""
    got, chk, ms = {}, {}, {}
    for line in text.splitlines():
        p = line.split("\t")
        if len(p) != 3:
            continue
        if p[0] == "chk":
            chk[p[1]] = p[2]
        elif p[0] == "ms":
            ms[p[1]] = float(p[2])
        else:
            got[p[0]] = (float(p[1]), p[2])
    for op, t in ms.items():
        got[op] = (t, chk.get(op))
    return got


def main():
    OUT.mkdir(exist_ok=True)
    table, checks = {}, {}
    for name, (build, run) in VARIANTS.items():
        if build and subprocess.run(build, cwd=HERE, env=ENV).returncode != 0:
            sys.exit(f"build failed: {name}")
        table[name], checks[name] = {}, {}
        ops = OPS + ["aheap_push", "aheap_pop"] if name == "Bend" else OPS
        for index, op in enumerate(ops):
            times = []
            selector = str(index) if name == "Bend" else op
            for _ in range(RUNS):
                r = subprocess.run([*run, selector], cwd=HERE, env=ENV, capture_output=True, text=True)
                if r.returncode != 0:
                    sys.exit(f"{name} {op} failed:\n{r.stderr}")
                result = parse(r.stdout)
                if set(result) != {op} or result[op][1] is None:
                    sys.exit(f"{name} expected only {op} with a checksum: {result}")
                ms, checksum = result[op]
                if checks[name].setdefault(op, checksum) != checksum:
                    sys.exit(f"{name} {op}: checksum changed between runs")
                times.append(ms)
            table[name][op] = min(times)
        print(f"ran {name}", file=sys.stderr)

    for op in OPS:
        seen = {n: c[op] for n, c in checks.items()}
        if op.startswith("heap_"):
            seen["AHeap"] = checks["Bend"]["a" + op]
        if len(set(seen.values())) > 1:
            sys.exit(f"checksum mismatch in {op}: {seen}")

    names = list(table)
    print("| op | " + " | ".join(names) + " |")
    print("|---|" + "---:|" * len(names))
    for op in OPS:
        print(f"| {op} | " + " | ".join(f"{table[n][op]:,.1f}" for n in names) + " |")
        if op.startswith("heap_"):
            print(f"| a{op} | " + " | ".join(f"{table[n]['a' + op if n == 'Bend' else op]:,.1f}" for n in names) + " |")
    print()
    print("| op | checksum |")
    print("|---|---:|")
    for op in OPS:
        print(f"| {op} | {next(iter(checks.values()))[op]} |")


main()
