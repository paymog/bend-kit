# Bech32 benchmark

This times 10,000 decode-then-encode rounds of a Taproot address in Bend, Rust, JavaScript (Bun), and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cargo`, `bun`, and `uv`. Cargo fetches `bech32`, `bun install --frozen-lockfile` fetches `bech32` into `node_modules/`, and `uv` fetches `bech32m`. Binaries go to `out/`. Git ignores both. The run exits non-zero if a build fails or two languages print different strings.

## Input

The address is `bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0` (Bech32m, 62 characters), from the BIP350 tests. Each round decodes the string to the variant, hrp, and 5-bit values, and encodes them again. The next round decodes that output. Every program prints the final string as its checksum, which must equal the input.

- **Bend**: `B32.decode` and `B32.encode`.
- **Rust**: the `bech32` crate 0.9.1 (`decode` and `encode` with `Variant`).
- **Bun**: `bech32` 2.0.0 from npm (`bech32m.decode` and `bech32m.encode`).
- **Python**: `bech32m` 1.0.0 from PyPI (`bech32_decode` and `bech32_encode`). The older `bech32` package has no Bech32m.
- **C** is left out. The C standard library has no Bech32, and the reference `segwit_addr.c` is not packaged in Homebrew.

## Results

M4 Pro, macOS 27.2.1, arm64, 2026-12-27. Median of five runs (`python3 run.py 5`).

| variant | ms | µs/round | vs fastest |
|---:|---:|---:|---:|
| Rust | 7.5 | 0.75 | 1.0x |
| Bun | 12.8 | 1.28 | 1.7x |
| Python | 434.2 | 43.42 | 58.2x |
| Bend | 17.3 | 1.73 | 2.3x |

Bend keeps the checksum state in one `U32`, as Rust and Bun do. It still builds a list of the 5-bit values and a `String` for the text.

## Before and after 0.2.0.0

Version 0.1.0.2 kept the state as six `Nat` symbols, computed XOR by division, and searched the charset string for each character. CPU cycles for each call on the same address, best of five.

| call | 0.1.0.2 | 0.2.0.0 | faster |
|---|---:|---:|---:|
| decode | 84,191 | 4,896 | 17.2x |
| encode, with its input list | 86,926 | 3,966 | 21.9x |

The benchmark round went from 39.15 to 1.73 µs.

Versions: Bend 2.0.40, Rust 1.100.1, Bun 1.4.4, Python 3.15.2.
