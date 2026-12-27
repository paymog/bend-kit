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

M4 Pro, macOS 27.2.1, arm64, 2026-12-27. Median of five runs (`python3 run.py 5`).

| variant | ms | µs/round | vs fastest |
|---:|---:|---:|---:|
| Rust | 8.6 | 0.86 | 1.0x |
| Bun | 23.3 | 2.33 | 2.7x |
| Python | 66.2 | 6.62 | 7.7x |
| Bend | 15.0 | 1.50 | 1.8x |

Bend groups several digits in one `Nat` limb for the base conversion, and finds each character with a `match`. Rust works on byte arrays.

## Before and after 0.3.0.0

Version 0.2.0.0 searched the alphabet string for each character and converted one digit at a time. CPU cycles for each call, best of five. Each figure includes 420 to 750 cycles that make the input.

| call | 0.2.0.0 | 0.3.0.0 | faster |
|---|---:|---:|---:|
| decode | 16,822 | 1,888 | 8.9x |
| encode | 10,830 | 3,024 | 3.6x |

The benchmark round went from 10.48 to 1.50 µs.

Versions: Bend 2.0.40, Rust 1.100.1 (`bs58` 0.5.1), Bun 1.4.4, Python 3.15.2.
