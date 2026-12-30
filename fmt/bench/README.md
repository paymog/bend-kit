# Shortest F32 benchmark

This times `F32.shortest`, which prints the shortest decimal that reads back to the same `F32`, against the standard printers of C, Rust, Python, and JavaScript.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cc`, `rustc`, `bun`, `node`, `python3`, and numpy. Binaries go to `out/`, which git ignores. The run takes about 10 seconds. It exits non-zero if a build fails, or if two programs disagree on a checksum.

## The work

N = 50000 words from the u32 LCG `s = s*1664525 + 1013904223`, seeded with 1. Each word is read as the bits of an `F32`. Every program builds the words before it starts the clock.

Each word prints in Python `repr` style: plain from 1e-4 up to 1e16, scientific outside, `.0` on whole numbers, `nan`, `inf`, and `-0.0`. The checksum is 32-bit FNV-1a over every string, each followed by `\n`.

When two shortest decimals are equally near the value, every program takes the one with the even last digit, as Ryu and numpy do.

| language | shortest digits |
|---|---|
| Bend | `Fmt.F32.shortest`: Schubfach with cached powers of ten and `U32` products |
| C | `snprintf("%.*e")` for 1 to 9 digits until `strtof` reads the value back |
| Rust | `format!("{:.*e}")` for 1 to 9 digits until `parse::<f32>` reads the value back. `{:e}` gives the shortest digits in one call, but it breaks exact ties upward. |
| Python | numpy `format_float_scientific(unique=True)`. Python has no `float32`. |
| JavaScript | `toExponential` for 1 to 9 digits until `Math.fround` reads the value back. It breaks exact ties upward, so a 40-digit expansion finds ties and steps an odd last digit down. |

Each baseline reshapes its digits and exponent into `repr` style. That glue is the same in every language.

## Results

M4 Pro, macOS, 2026-12-30. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1. Median of three runs in ms. This run omitted Python because numpy was unavailable.

| op | C | Rust | Bun | Node | Bend |
|---|---:|---:|---:|---:|---:|
| short | 43.228 | 41.489 | 88.277 | 96.747 | 7.560 |

| op | checksum |
|---|---:|
| short | 3985549205 |

## Reading it

- Bend takes about 151 ns per value, down from 28.5 µs. The old printer shifted 14 limbs one bit at a time and divided by repeated subtraction. The new printer scales the value and its two rounding boundaries once, then picks the shortest decimal inside the interval.
- The C and Rust loops format up to nine times per value, so they are not the fastest possible printers either.

## Caveats

- Bend times itself with `Time.mono`, a nanosecond clock.
- One machine, one thread.
