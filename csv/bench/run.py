#!/usr/bin/env python3
"""Write the input, build and run the CSV benchmark; print a markdown table. See README.md."""
import csv, io, os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
ROWS = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
OPS = ["parse", "encode"]
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1"}

# name -> (build argv or None, run argv). Every program reads out/doc.csv and prints `op<TAB>ms<TAB>checksum` per op.
VARIANTS = {
    "Rust": (["cargo", "build", "--release", "-q", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs"], [OUT / "rs" / "release" / "rs"]),
    "Python": (None, ["python3", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


# Every row has five fields, so no writer quotes a lone empty field.
def row(i):
    note = ["plain", "has, comma", 'say "hi"', "two\r\nlines", ""][i % 5]
    return [str(i), f"user {i}", note, str(i * 7 % 1000), f"t{i % 13}"]


def main():
    OUT.mkdir(exist_ok=True)
    buf = io.StringIO(newline="")
    csv.writer(buf, lineterminator="\r\n").writerows(row(i) for i in range(ROWS))
    doc = buf.getvalue().encode()
    (OUT / "doc.csv").write_bytes(doc)
    (OUT / "rows").write_bytes("\x1e".join("\x1f".join(row(i)) for i in range(ROWS)).encode())
    print(f"input {len(doc):,} bytes, {ROWS} rows", file=sys.stderr)

    table, checks = {}, {}
    for name, (build, run) in VARIANTS.items():
        if build:
            subprocess.run(build, cwd=HERE, env=ENV, check=True)
        table[name], checks[name] = {}, {}
        for op in OPS:
            times = []
            for _ in range(RUNS):
                r = subprocess.run([*run, op], cwd=HERE, env=ENV, capture_output=True, text=True, check=True)
                label, ms, checksum = r.stdout.strip().split("\t")
                if label != op or not checksum.isdecimal() or checksum != checks[name].setdefault(op, checksum):
                    sys.exit(f"{name} {op}: invalid result or checksum mismatch: {r.stdout}")
                times.append(float(ms))
            table[name][op] = min(times)
        print(f"ran {name}", file=sys.stderr)

    for op in OPS:
        seen = {checks[n].get(op) for n in checks}
        if len(seen) != 1:
            sys.exit(f"checksum mismatch in {op}: {[(n, checks[n].get(op)) for n in checks]}")
        print(f"{op} checksum {seen.pop()}", file=sys.stderr)

    names = list(table)
    print("| op | " + " | ".join(names) + " |")
    print("|---|" + "---:|" * len(names))
    for op in OPS:
        best = min(t[op] for t in table.values())
        digits = 3 if best < 1 else 1
        cells = [f"{t[op]:,.{digits}f} ({t[op] / best:.1f}x)" if best else f"{t[op]:,.3f}" for t in table.values()]
        print(f"| {op} | " + " | ".join(cells) + " |")


main()
