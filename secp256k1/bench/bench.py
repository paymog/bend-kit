"""secp256k1 benchmark in Python: N chained ECDSA and BIP340 sign-and-verify rounds with coincurve (see README.md)."""
import time

from coincurve import PrivateKey, PublicKeyXOnly

N = 1000


def compact(der):
    rl = der[3]
    r = der[4:4 + rl]
    s = der[6 + rl:]
    return r[-32:].rjust(32, b"\0") + s[-32:].rjust(32, b"\0")


key = PrivateKey(bytes([1]) * 32)
pub = key.public_key
h = bytes(32)
t0 = time.perf_counter()
for _ in range(N):
    der = key.sign(h, hasher=None)
    if not pub.verify(der, h, hasher=None):
        raise SystemExit("ecdsa verify failed")
    sig = compact(der)
    h = sig[:32]
print(f"ecdsa\t{(time.perf_counter() - t0) * 1e3:.3f}\t{sig.hex()}")

xonly = PublicKeyXOnly(key.public_key.format()[1:])
m = bytes(32)
t0 = time.perf_counter()
for _ in range(N):
    sig = key.sign_schnorr(m, bytes(32))
    if not xonly.verify(sig, m):
        raise SystemExit("schnorr verify failed")
    m = sig[:32]
print(f"schnorr\t{(time.perf_counter() - t0) * 1e3:.3f}\t{sig.hex()}")
