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

M4 Pro, macOS 27.2.1, 2026-12-30. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Command: `python3 run.py 5`. Best of five runs in ms. Zero means the fold finished within one clock tick.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| fold | 0 | 0 | 0.023 | 0.018 | 0.018 | 0.01175 |
| add | 0.000125 | 0.000125 | 0.099 | 0.053 | 0.117 | 0.011083 |
| mul | 0.000167 | 0.000125 | 0.098 | 0.053 | 0.118 | 0.013542 |
| div | 0.000208 | 0.000125 | 0.107 | 0.054 | 0.116 | 0.250292 |
| show | 0.501042 | 0.174 | 0.152 | 0.15 | 0.669 | 0.50025 |
| read | 0.025666 | 0.025 | 0.165 | 0.142 | 0.401 | 0.619917 |
| sqrt | 0.000291 | 0.00025 | 0.144 | 0.085 | 0.227 | 0.17 |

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

The same isolated driver measured `dcece6e` and `0.1.5.0`. Treat small differences on the unchanged arithmetic paths as noise.

| op | before (ms) | after (ms) | speedup |
|---|---:|---:|---:|
| fold | 0.013375 | 0.01175 | 1.14x |
| add | 0.013375 | 0.011083 | 1.21x |
| mul | 0.013959 | 0.013542 | 1.03x |
| div | 0.253959 | 0.250292 | 1.01x |
| show | 0.666458 | 0.50025 | 1.33x |
| read | 1.486375 | 0.619917 | 2.40x |
| sqrt | 0.228583 | 0.17 | 1.34x |

Numeric inputs skip the lowercase copy. The reader and printer carry a Boolean into the next digit step instead of allocating two closures per digit. Square root still takes 54 restoring steps, but selects between two sets of words instead of branching before subtraction.

The fast paths use 128-bit cached powers with conservative error bounds. Printing removes digits from the exact rounding interval, as in Ryu, after a Grisu-style cached-power scale. Parsing accepts a 64-by-128-bit product only when both error bounds round alike, as in Eisel-Lemire. An uncertain product, an uncertain boundary floor, or a parser significand longer than 19 digits uses the old exact path. The benchmark measures the full public functions, including parsing, text allocation, table lookup, and fallback selection.
