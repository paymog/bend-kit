# Base58 benchmark

This times 10,000 encode-then-decode rounds of a 25-octet P2PKH payload in Bend, Rust, JavaScript (Bun), and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cargo`, `bun`, and `uv`. Cargo fetches `bs58`, `bun install --frozen-lockfile` fetches `bs58` into `node_modules/`, and `uv` fetches `base58`. Binaries go to `out/`. Git ignores both. The run exits non-zero if a build fails or two languages print different text.

## Input

The payload is `00eb15231dfceb60925886b67d065299925915aeb172c06647`, a version octet, a 20-octet key hash, and a 4-octet checksum. Each round decodes the text that the round before encoded, so no round can be skipped. Every program prints the final text as its checksum: **1NS17iag9jJgTHD1VXjvLCEnZuQ3rJDE9L**.

- **Bend**: `B58.decode.bytes(B58.encode.bytes(b))`.
- **Rust**: the `bs58` crate 0.5.
- **Bun**: `bs58` 6.0.0 from npm.
- **Python**: `base58` 2.1.1 from PyPI.
- **C** is left out. The C standard library has no Base58, and no C library for it is packaged in Homebrew.

## Results

M4 Pro, macOS 27.2.1, arm64, 2026-12-10. Median of three runs (`python3 run.py`).

| variant | ms | µs/round | vs fastest |
|---:|---:|---:|---:|
| Rust | 8.6 | 0.86 | 1.0x |
| Bun | 22.5 | 2.25 | 2.6x |
| Python | 64.9 | 6.49 | 7.5x |
| Bend | 104.8 | 10.48 | 12.2x |

Bend does the base conversion on `Nat` digit lists, one list cell per digit, and builds a `String` for the text. Rust works on byte arrays.

Versions: Bend 2.0.40, Rust 1.100.1 (`bs58` 0.5.1), Bun 1.4.4, Python 3.15.2.
