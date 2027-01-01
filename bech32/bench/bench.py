"""Bech32 benchmark in Python: N decode-then-encode rounds with the bech32m package (see README.md)."""
import time

from bech32m.codecs import bech32_decode, bech32_encode

N = 10000
s = "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0"
t0 = time.perf_counter()
for _ in range(N):
    hrp, data, spec = bech32_decode(s)
    s = bech32_encode(hrp, bytes(data), spec)
print(f"roundtrip\t{(time.perf_counter() - t0) * 1e3:.3f}\t{s}")
