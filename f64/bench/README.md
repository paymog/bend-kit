# F64 benchmark

The benchmark compares Bend soft floats with hardware doubles in C, Rust, Python, and JavaScript. Each timed operation runs in a fresh process. Input generation and checksum verification are outside the clock.

## Run

```sh
python3 run.py      # best of 3 runs
python3 run.py 5    # best of 5 runs
```

You need `bend`, `cc`, `rustc`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. It exits non-zero if a build fails, or if two programs disagree on the checksum.

## The work

**fold.** The six values, as high and low words, are `1`, `1.5`, `3`, `2^-53`, the minimum subnormal, and `-1`. For each pair the fold xors the high word of the sum, the product, and the quotient. Every program prints that word.

**add**, **mul**, **div**. Take non-overlapping pairs from the generated doubles below. Apply one operation to each pair (500 operations) and xor both words of each result.

**show** and **read**. Each program makes 1000 xorshift32 pairs from seed 611, takes each pair as the high and low words of a double, and keeps the finite ones. `show` times writing each double as text. `read` times parsing that text once. Both checksums xor the two words of each parsed value.

**sqrt.** Compute the square root of the absolute value of each generated finite double. The checksum xors both result words. C uses `sqrt`, Rust uses `f64::sqrt`, Python uses `math.sqrt`, and JavaScript uses `Math.sqrt`.

| language | show | read |
|---|---|---|
| C | `snprintf("%.17g")` | `strtod` |
| Rust | `format!("{:?}")` | `str::parse::<f64>` |
| Python | `repr` | `float` |
| JavaScript | `String` | `Number` |
| Bend | `F64.show` | `F64.read` |

C's `%.17g` always writes 17 significant digits. The other printers write the shortest text that reads back. So C reads longer text than the others. Rust uses the standard library, not the `ryu` crate: `rustc` alone cannot build a crate dependency, and `{:?}` is already shortest round-trip.

Bend uses the soft-float in `f64.bend`. The other languages use a hardware double. The C program copies the words with `memcpy`, so it assumes a little-endian host.

## Results

M4 Pro, macOS 27.2.1, 2026-12-31. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Command: `python3 run.py 5`. Best of five runs in ms. Zero means the fold finished within one clock tick.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| fold | 0 | 0 | 0.026 | 0.023 | 0.019 | 0.005375 |
| add | 0.000208 | 0.000125 | 0.1 | 0.058 | 0.123 | 0.012125 |
| mul | 0.000209 | 0.000125 | 0.097 | 0.059 | 0.121 | 0.013791 |
| div | 0.000167 | 0.000292 | 0.105 | 0.058 | 0.121 | 0.046416 |
| show | 0.529875 | 0.173292 | 0.157 | 0.164 | 0.677 | 0.511958 |
| read | 0.027 | 0.025333 | 0.186 | 0.151 | 0.399 | 0.45475 |
| sqrt | 0.00025 | 0.00025 | 0.143 | 0.097 | 0.232 | 0.167708 |

| op | checksum |
|---|---:|
| fold | 2245001216 |
| add | 2504300857 |
| mul | 242462561 |
| div | 225391775 |
| show | 1004543192 |
| read | 1004543192 |
| sqrt | 2240408756 |

### Bend before and after

The same isolated driver measured `0.1.5.0` and `0.1.6.0`. Only division, decimal input and the separate running sum changed. Differences on the other paths show how much timings varied on the shared machine.

| op | before (ms) | after (ms) | speedup |
|---|---:|---:|---:|
| fold | 0.014334 | 0.005375 | 2.67x |
| add | 0.015083 | 0.012125 | 1.24x |
| mul | 0.016916 | 0.013791 | 1.23x |
| div | 0.305333 | 0.046416 | 6.58x |
| show | 0.603125 | 0.511958 | 1.18x |
| read | 0.756625 | 0.454750 | 1.66x |
| sqrt | 0.200125 | 0.167708 | 1.19x |
| running sum | 0.115500 | 0.049875 | 2.32x |

Run `out/bend packed`, `out/bend unpacked` and `out/bend traverse` separately after `run.py`. The first two sum the same 10,000 values as `stats.mean` with `F64.add` and `Parts.add` respectively. Both give checksum `3239280634`. Traversing the list and xoring the words alone took 0.034083 ms.

Division now takes a six-bit shift and ten 11-bit shifts instead of 169 single-bit steps. Each estimate needs at most one correction. A separate C timing probe using only 32-bit words for the arithmetic took 0.008796 ms for the same 500 divisions and 0.035564 ms for the positive running sum. It used five quotient digits after normalization and a sticky remainder. These are software reference costs, not the hardware C column above.

The reader now processes up to four 16-bit limbs in one frame per decimal digit. Longer coefficients still use arbitrary precision. Traversing the 1,000 input strings and xoring their characters alone took 0.085208 ms.

The fast paths use 128-bit cached powers with conservative error bounds. Printing removes digits from the exact rounding interval, as in Ryu, after a Grisu-style cached-power scale. Parsing accepts a 64-by-128-bit product only when both error bounds round alike, as in Eisel-Lemire. An uncertain product, an uncertain boundary floor, or a parser significand longer than 19 digits uses the old exact path. The benchmark measures the full public functions, including parsing, text allocation, table lookup, and fallback selection.
