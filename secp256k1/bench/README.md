# secp256k1 benchmark

This times 1,000 chained ECDSA sign-and-verify rounds and 1,000 chained BIP340 Schnorr sign-and-verify rounds in Bend, C, Rust, JavaScript (Bun), and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `clang`, `cargo`, `bun`, `uv`, and libsecp256k1 (`brew install secp256k1`). `run.py` builds C against `/opt/homebrew/opt/secp256k1`; set `SECP256K1_PREFIX` for another install. Cargo fetches the `secp256k1` crate, `bun install --frozen-lockfile` fetches `@noble/curves` into `node_modules/`, and `uv` fetches `coincurve` for Python 3.13. Binaries go to `out/`. Git ignores both. The run exits non-zero if a build fails, a signature does not verify, or two languages print different signatures.

## Input

The secret key is 32 octets of `0x01`. The first message is 32 zero octets. Each round signs the message, verifies the signature, and takes the first 32 octets of the signature as the next message, so no round can be skipped or reordered. ECDSA uses the RFC 6979 nonce with low S. Schnorr uses 32 zero octets of aux randomness.

- **Bend**: `ecdsa.sign.words` and `ecdsa.verify.words`, then `schnorr.sign.words` and `schnorr.verify.words`. Each call copies words to octets and back. `schnorr.sign.words` builds the keypair on every call.
- **C**: libsecp256k1 directly. C has no secp256k1 in its standard library.
- **Rust**: the `secp256k1` crate 0.31, Bitcoin Core's library behind safe bindings.
- **Bun**: `@noble/curves` 1.9.7, pure JavaScript. Bun's `node:crypto` has secp256k1 ECDSA through BoringSSL but no BIP340.
- **Python**: `coincurve` 21.0.0, CFFI bindings to libsecp256k1. The standard library has no elliptic curves.

Every program prints the last signature as its checksum. Expected:

- ecdsa: **891210cd9d4db6d1a59db81d9a38cb740588cbece9cee2833a3a4d6c43034b7355f8f37289fdcc34bffd402f66e0af776da8211705ffd3a9cad5d6d63435a637**
- schnorr: **4ed174e104e6f467398db89963d427d053228e0ec2a811ce43d1612421969ae14ae7218bfef8101f768c786ab1f99de38a7ffe1f8f5065fe08b539afa2148b17**

## Results

M4 Pro, macOS 27.2.1, arm64, 2026-12-10. Median of three runs (`python3 run.py`). Times are in ms.

| variant | ecdsa ms | µs/round | vs fastest | schnorr ms | µs/round | vs fastest |
|---:|---:|---:|---:|---:|---:|---:|
| C | 26.4 | 26.4 | 1.0x | 22.5 | 22.5 | 1.0x |
| Rust | 26.4 | 26.4 | 1.0x | 22.8 | 22.8 | 1.0x |
| Bun | 346.5 | 346.5 | 13.1x | 609.3 | 609.3 | 27.1x |
| Python | 28.6 | 28.6 | 1.1x | 45.6 | 45.6 | 2.0x |
| Bend | 30.2 | 30.2 | 1.1x | 34.5 | 34.5 | 1.5x |

C, Rust, Python, and Bend all run libsecp256k1, so they differ only in call overhead. Bend's Schnorr gap is mostly the keypair it builds on each sign. Bun runs pure JavaScript curve arithmetic.

Versions: Bend 2.0.40, libsecp256k1 0.8.0, Apple clang 21.0.0, Rust 1.100.1, Bun 1.4.4, Python 3.13.18.
