"""Base58 benchmark in Python: N encode-then-decode rounds with the base58 package (see README.md)."""
import time

import base58

N = 10000
b = bytes.fromhex("00eb15231dfceb60925886b67d065299925915aeb172c06647")
t0 = time.perf_counter()
for _ in range(N):
    b = base58.b58decode(base58.b58encode(b))
print(f"roundtrip\t{(time.perf_counter() - t0) * 1e3:.3f}\t{base58.b58encode(b).decode()}")
