#!/usr/bin/env python3
"""Build and run the BigInt benchmark; print a markdown table. See README.md."""
import os, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
RUNS = int(sys.argv[1]) if len(sys.argv) > 1 else 3
OPS = {"mul": 20000, "div": 5000, "read": 60000, "show": 120000}
X = "12345678901234567890123456789012345678901234567890123456789012345678901234567"
Y = "170141183460469231731687303715884105727"
ENV = {**os.environ, "BEND_NO_TELEMETRY": "1", "NODE_NO_WARNINGS": "1"}
SSL = os.environ.get("OPENSSL_PREFIX", "/opt/homebrew/opt/openssl@3")

# name -> (build argv or None, run argv).
VARIANTS = {
    "C": (["cc", "-O2", f"-I{SSL}/include", "-o", OUT / "c", "bench.c", f"-L{SSL}/lib", "-lcrypto"], [OUT / "c"]),
    "Rust": (["cargo", "build", "-q", "--release", "--manifest-path", "rs/Cargo.toml", "--target-dir", OUT / "rs"],
             [OUT / "rs" / "release" / "bench"]),
    "Bun": (None, ["bun", "bench.ts"]),
    "Node": (None, ["node", "--no-warnings", "bench.ts"]),
    "Python": (None, ["python3", "bench.py"]),
    "Bend": (["bend", "bench.bend", "-o", OUT / "bend"], [OUT / "bend"]),
}


def main():
    OUT.mkdir(exist_ok=True)
    checks = {}
    print("| variant | " + " | ".join(f"{op} ms" for op in OPS) + " |")
    print("|---|" + "---:|" * len(OPS))
    for name, (build, run) in VARIANTS.items():
        if build:
            subprocess.run(build, cwd=HERE, env=ENV, check=True)
        times = []
        for op, count in OPS.items():
            runs = []
            for _ in range(RUNS):
                result = subprocess.check_output([*run, op, str(count), X, Y], cwd=HERE, env=ENV, text=True)
                label, ms, chk = result.strip().split("\t")
                if label != op or checks.setdefault(op, chk) != chk:
                    sys.exit(f"{name}: expected {op} checksum {checks.get(op)}, got {result}")
                runs.append(float(ms))
            times.append(f"{min(runs):.3f}")
        print(f"| {name} | " + " | ".join(times) + " |", flush=True)
    print("Checksums:", checks)


main()
