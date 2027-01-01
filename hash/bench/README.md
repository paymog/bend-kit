# Hash benchmark

This times each hash in `hash` on one fixed input, in Bend and in C, Rust, JavaScript (Bun and Node), and Python. It also measures a CRC-32 short-input matrix in Bend and Python zlib.

## Run

```sh
python3 run.py      # best of 3 per operation; median for the short matrix
python3 run.py 5    # 5 runs
```

You need `bend`, `clang` with zlib, `pkg-config` with libsodium, `rustc`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. It exits non-zero if a build fails, or if two languages print different hashes for one op.

## Input

16,777,213 bytes (2^24 - 3), byte `i` is `i mod 251`. The length leaves a tail on every path: 1 byte past a word, 5 past a 64-bit lane, 13 past an xxh32 stripe, and 29 past an xxh64 stripe. Each program builds the input before any timer starts, times only the hash, and prints the hash in hex as its checksum. Seeds and SipHash keys are 0. The `crc32_short` op hashes the first 16 bytes of the input 100,000 times, so it times the cost of one call on a short input.

| op | checksum |
|---|---|
| crc32 | `b99c61cb` |
| crc32_short | `cecee288` |
| adler32 | `1a0c3336` |
| fnv1a32 | `d3ed8073` |
| fnv1a64 | `c4b7033804d9b153` |
| xxh32 | `c004c50d` |
| xxh64 | `ba036b508762d94b` |
| siphash13 | `5499ab03ca48bea5` |
| siphash24 | `f0c18ef62990dd94` |

## Short-input matrix

Run `python3 run.py 3` from this directory. The runner prints compiler versions, checks all 36 Bend checksums against Python's standard `zlib.crc32`, and reports median batch times and Bend nanoseconds per call. Missing rows or changed checksums fail the run.

Each sample hashes one buffer 100,000 times. Input construction runs before the timer. The timed loop retains the buffer and returns the last CRC. Times include loop overhead; Python uses a scalar loop, not a list of results. Patterns are zero bytes, incrementing bytes (`byte[i] = i`), and deterministic mixed bytes (`byte[i] = ((i * 73 + 19) ^ (i * i * 11)) & 255`). Each length starts at byte index zero.

M4 Pro, macOS, 2026-12-31, `hash` 0.4.5.0. Median of three matrix processes per language. Each matrix runs separately from the main operations.

| pattern | bytes | checksum | Bend ms | Python zlib ms | Bend ns/call |
|---|---:|---|---:|---:|---:|
| zero | 0 | `00000000` | 0.251500 | 2.487000 | 2.515 |
| zero | 1 | `d202ef8d` | 0.287084 | 3.437000 | 2.871 |
| zero | 3 | `ff41d912` | 0.411542 | 4.394000 | 4.115 |
| zero | 4 | `2144df1c` | 0.491709 | 3.083000 | 4.917 |
| zero | 7 | `9d6cdf7e` | 0.404000 | 3.720000 | 4.040 |
| zero | 8 | `6522df69` | 0.455292 | 3.634000 | 4.553 |
| zero | 15 | `d7d303e7` | 0.479084 | 4.412000 | 4.791 |
| zero | 16 | `ecbb4b55` | 0.438167 | 5.167000 | 4.382 |
| zero | 17 | `c9eff1bd` | 0.476916 | 5.355000 | 4.769 |
| zero | 31 | `6909acb0` | 0.903625 | 8.799000 | 9.036 |
| zero | 32 | `190a55ad` | 1.233250 | 3.125000 | 12.332 |
| zero | 33 | `7a7c3a8d` | 1.086791 | 3.565000 | 10.868 |
| incrementing | 0 | `00000000` | 0.253750 | 2.473000 | 2.537 |
| incrementing | 1 | `d202ef8d` | 0.268708 | 3.439000 | 2.687 |
| incrementing | 3 | `0854897f` | 0.260709 | 3.039000 | 2.607 |
| incrementing | 4 | `8bb98613` | 0.264292 | 3.505000 | 2.643 |
| incrementing | 7 | `ad5809f9` | 0.307250 | 3.698000 | 3.072 |
| incrementing | 8 | `88aa689f` | 0.279250 | 3.642000 | 2.792 |
| incrementing | 15 | `a06c675e` | 0.396583 | 4.443000 | 3.966 |
| incrementing | 16 | `cecee288` | 0.381583 | 5.462000 | 3.816 |
| incrementing | 17 | `2c183a19` | 0.407583 | 5.059000 | 4.076 |
| incrementing | 31 | `4d786d77` | 1.144833 | 10.178000 | 11.448 |
| incrementing | 32 | `91267e8a` | 0.741791 | 3.585000 | 7.418 |
| incrementing | 33 | `e4908305` | 0.766292 | 3.601000 | 7.663 |
| mixed | 0 | `00000000` | 0.267833 | 2.458000 | 2.678 |
| mixed | 1 | `56bcae53` | 0.268250 | 3.393000 | 2.683 |
| mixed | 3 | `80bf342c` | 0.263834 | 3.431000 | 2.638 |
| mixed | 4 | `7353c3c7` | 0.263375 | 3.553000 | 2.634 |
| mixed | 7 | `c1b4bca4` | 0.307125 | 3.926000 | 3.071 |
| mixed | 8 | `7aa48464` | 0.276792 | 4.625000 | 2.768 |
| mixed | 15 | `1faad43c` | 0.399042 | 5.394000 | 3.990 |
| mixed | 16 | `37c8fb54` | 0.443750 | 5.619000 | 4.438 |
| mixed | 17 | `f1ec40c9` | 0.474416 | 5.823000 | 4.744 |
| mixed | 31 | `90b6db35` | 0.845375 | 10.495000 | 8.454 |
| mixed | 32 | `25f00e0b` | 0.670709 | 3.379000 | 6.707 |
| mixed | 33 | `fa25a71d` | 0.693541 | 3.649000 | 6.935 |

The 16-byte incrementing input does not represent all callers.

## Rotated 32-byte boundary

Run `python3 boundary.py 5 boundary.csv` from this directory. This builds
`boundary.bend`, which reuses the matrix input builder, timer, and 100,000-call
loop from `bench.bend`. Each fresh process runs nine rotations of the nine
pattern/length rows. Rotation `r` starts at row `r` and wraps around. Each row
thus occupies each timed position once per process. Input construction is
outside the timer. The runner rejects missing rows, wrong row order, and any
checksum that differs from Python's standard `zlib.crc32`.

M4 Pro, macOS 26.7.2 arm64, 2026-11-26. Baseline: `hash` 0.3.2.2 at
`666d99b`. Bend 2.0.40, Apple clang 21.0.0 (clang-2100.4.1.1), Python
3.14.6. Five fresh processes, one at a time, give 45 samples per row and
405 samples in total. [boundary.csv](boundary.csv) retains every sample,
with process, rotation, position, call count, time, and checksum. Times
below are milliseconds per 100,000 calls, including the repeat loop.

| pattern | bytes | median ms | min ms | max ms |
|---|---:|---:|---:|---:|
| zero | 31 | 0.684125 | 0.636708 | 0.834750 |
| zero | 32 | 0.629250 | 0.563291 | 0.669875 |
| zero | 33 | 0.638667 | 0.588750 | 0.744959 |
| incrementing | 31 | 0.737542 | 0.683667 | 0.801667 |
| incrementing | 32 | 0.472125 | 0.429917 | 0.528709 |
| incrementing | 33 | 0.497084 | 0.467584 | 0.552917 |
| mixed | 31 | 0.739750 | 0.680791 | 0.816208 |
| mixed | 32 | 0.445209 | 0.424333 | 0.513917 |
| mixed | 33 | 0.476916 | 0.444667 | 0.512625 |

The medians by timed position, across all rows and processes, are
0.604125, 0.614792, 0.595209, 0.630583, 0.629250, 0.612459, 0.606792,
0.629959, and 0.630333 ms. Each position has the same mix of rows.
The 0.035124 ms position-median range is smaller than the 32-byte zero
versus incrementing gap (0.157125 ms), or the zero versus mixed gap
(0.184041 ms). In all five processes, the zero 32-byte median exceeds
both other 32-byte medians. Its individual samples do not overlap theirs.
The pattern cost therefore survives row rotation in this build.

The previous 1.076541 ms zero 32-byte median does not reproduce. This
experiment does not assign that earlier excess to order alone: it uses
a separate entry point and cannot remove machine or code-layout effects.
Rotation balances timed position, not every possible predecessor pair.
At 31 bytes, zero is faster than the other patterns. At 32 and 33, it
is slower. The boundary reduces the median for every pattern, but by
different amounts. There is no general 32-byte slowdown.

### Generated-code inspection

From the repo root:

```sh
bend hash/bench/boundary.bend -o hash/bench/out/boundary.c
clang -O2 -S hash/bench/out/boundary.c -o hash/bench/out/boundary.s
```

- **Path selection:** generated C `spin____hash_crc32` compares the
  logical length with 32. The assembly retains `cmp w12, #32` and
  `b.lo` inside the repeat loop. No branch inspects the byte pattern.
  Thus pattern differences at a fixed length do not select another path.
- **Table work:** `spin____hash_crc_tab*` emits `TAB_AT`, not a
  256-way runtime branch. Assembly uses indexed constant-table `ldr`
  instructions and XORs. The 31-byte path performs seven word updates
  (four table reads each), then three byte updates: 31 table reads.
  The 32-byte path performs two 16-byte updates: 32 table reads.
  The 33-byte path adds one byte update: 33 table reads.
  Table addresses depend on the input and CRC state. There is no
  zero-specific instruction path. Cache or load scheduling could explain
  part of the pattern gap, but these timings do not prove that cause.
- **Loop work:** `spin_bench_short` counts down and calls the CRC on
  the same retained buffer. The native assembly retains that outer loop;
  it does not hoist the hash out. At 31 bytes the word loop has seven
  iterations and the byte tail has three. At 32 bytes the block loop
  has two iterations and no byte tail. At 33 bytes it has two iterations
  and one byte tail. The generated folds carry scalar CRC state and
  read masked array indices. They allocate no per-word or per-block
  heap objects. The short word fold still reads ahead, and both paths
  still enter their tail helpers even when a tail count is zero.

These are operation counts and inclusive timings, not separate nanosecond
estimates for dispatch, loads, or loop control. The lower block-loop count
explains why more table reads need not mean a slower call. The remaining
pattern cost is reproducible here, but its hardware cause is unresolved.
Production code is unchanged. No candidate or optimization gain is claimed.
Any future candidate must use alternating AB/BA pairs and retain the
16 MB benchmark and its checksums.

Validation: `scripts/check.sh hash`, `scripts/native-check.sh hash`,
`scripts/publish.sh --check`, and `scripts/pins.sh` pass. The unchanged
`python3 hash/bench/run.py 1` also passes all cross-language and matrix
checksum checks. Its Bend 16 MB CRC time is 4.4 ms, checksum `b99c61cb`;
the other eight operation checksums remain as listed above. This one-run
check is not a performance comparison.

## Results

M4 Pro, macOS, 2026-12-31, `hash` 0.4.5.0. Best of three runs in ms. Each operation runs in a fresh process in every language. `Nx` is the multiple of the fastest variant for that op.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| crc32 | 0.565 (1.0x) | n/a | 2.191 (3.9x) | 0.870 (1.5x) | 0.884 (1.6x) | 3.476 (6.2x) |
| crc32_short | 0.877 (1.9x) | n/a | 1.171 (2.6x) | 5.648 (12.4x) | 5.559 (12.3x) | 0.454 (1.0x) |
| adler32 | 1.091 (1.0x) | n/a | 6.102 (5.6x) | n/a | 1.581 (1.4x) | 6.086 (5.6x) |
| fnv1a32 | n/a | n/a | n/a | n/a | n/a | 25.566 (1.0x) |
| fnv1a64 | n/a | n/a | n/a | n/a | n/a | 23.383 (1.0x) |
| xxh32 | n/a | n/a | 3.962 (1.9x) | n/a | n/a | 2.141 (1.0x) |
| xxh64 | n/a | n/a | 1.183 (1.0x) | n/a | n/a | 5.546 (4.7x) |
| siphash13 | n/a | 4.057 (1.0x) | n/a | n/a | 4.837 (1.2x) | 5.404 (1.3x) |
| siphash24 | 7.619 (1.0x) | n/a | n/a | n/a | n/a | 11.596 (1.5x) |

Versions: Bend 2.0.40, Apple clang 21.0.0, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2, libsodium 1.0.22.

### CRC-32 on long inputs

Starting at 128 bytes, two accumulators take alternate 16-byte blocks. Each advances by 32 bytes before its next block, so one need not wait for the other. Eight 16-entry tables advance the older state. The final merge restores the single CRC before the tail. Shorter messages keep the previous paths.

In a separate comparison alternating the two builds, the best of five long runs fell from 4.800 to 3.282 ms. The 16-byte batch took 0.417 and 0.423 ms. Four 256-entry tables instead of eight nibble tables took 2.463 ms versus 2.882 in the prototype, but compiling the importing benchmark took 5.53 s instead of 4.59 s (4.52 s before).

### Adler-32 and FNV-1a 64 improvements

With the same isolated harness on 0.4.2.0, CRC-32 took 4.176 ms, Adler-32 16.177 ms and FNV-1a 64 34.283 ms. Slicing-by-32 cut CRC-32 from 4.176 to 2.251 ms, but the 16 extra tables raised the native build time of an importing program from 4.5 to 10 s and the check of `hash.bend` from 1.9 to 3.3 s. We kept slicing-by-16 so other programs do not pay that cost.

Adler-32 now reduces the sums every 5,552 bytes instead of every word. FNV-1a 64 uses the prime's sparse high half. For xxHash64, combining the carries in two stages instead of separately took 4.228 ms versus 4.691 ms. That fell short of a 1.3x gain, so the general multiply stays unchanged.

### Earlier results

The `hash` 0.3.1.0 helper release was checked on 2026-11-20 with Bend 2.0.40 and one run per variant (`python3 run.py 1`). All eight checksums matched. Bend times in ms were CRC-32 6.6, short CRC-32 0.4, Adler-32 16.0, FNV-1a 32 17.0, FNV-1a 64 34.0, xxHash32 1.8, xxHash64 4.7, and SipHash-1-3 4.5.

`hash` 0.3.0.4 runs CRC-32 by slicing-by-8: eight table lookups per 64-bit lane, over eight tables, each a `match`. One word and then single bytes take the tail.

| `crc32` variant | `hash` | crc32 | crc32_short |
|---|---|---:|---:|
| one byte step at a time | 0.3.0.2 | 31.3 | 0.7 |
| slicing-by-4, `match` tables | 0.3.0.3 | 11.0 | 0.3 |
| slicing-by-8, `match` tables | 0.3.0.4 | 6.6 | 0.4 |
| slicing-by-8, one 2,048-entry `Array` table passed through the fold, lanes only | not kept | 7.4 | n/a |

An `Array.get` costs more than a 256-arm `match` in compiled Bend, so the tables stay `match` defs. `crc32_short` hashes 16 bytes, which is two lanes, and the lane fold costs about 0.1 ms more there than four words.

Before `hash` 0.3.0.2, `crc32` built its 256-entry table on every call, with 2,048 bit steps. In the same run setup, `hash` 0.3.0.1 took 23.4 ms for `crc32_short` and 33.1 ms for `crc32`. The table is now a `match` on the index, so no call builds it.

### Slicing-by-16 trial

M4 Pro, macOS, Bend 2.0.40, 2026-11-21. Native builds use the same `bench.bend` input and timers as above. Each round starts a fresh process for each variant. Variant order reverses on every round. The first trial uses ten rounds in the order baseline / slicing-by-16 / short words, then the reverse. Each later trial uses twelve baseline / candidate pairs, alternating AB and BA. No Bend processes run concurrently. All runs retain `b99c61cb` and `cecee288`.

| trial | variant | crc32 (ms) | crc32_short (ms) |
|---|---|---:|---:|
| 1 | 0.3.2.0 baseline, slicing-by-8 | 6.471 | 0.401 |
| 1 | slicing-by-16, no short path | 4.330 | 0.478 |
| 1 | slicing-by-8, words below 32 bytes | 6.456 | 0.372 |
| 2 | 0.3.2.0 baseline | 6.411 | 0.412 |
| 2 | slicing-by-16, words below 32 bytes (kept) | 4.248 | 0.372 |
| 3 | 0.3.2.0 baseline | 6.416 | 0.412 |
| 3 | slicing-by-16, short word loop without read-ahead | 4.209 | 0.376 |
| 4 | 0.3.2.0 baseline | 6.394 | 0.396 |
| 4 | slicing-by-16, unrolled short words | 4.376 | 0.465 |

The kept variant wins all twelve long-input pairs and eleven of twelve short-input pairs in trial 2. Long-input times range from 4.082 to 4.824 ms, against 6.115 to 6.576 ms. Short-input times range from 0.351 to 0.401 ms, against 0.370 to 0.437 ms. The medians improve by 33.7% and 9.8%. The 0.3 ms short-input goal is not met.

The short word loop without read-ahead does not show a clear gain over the existing word fold. Unrolling makes the short case slower. Neither is kept. The long path reads two 64-bit lanes per step and uses sixteen constant `match` tables. One lane, one word, and then bytes handle the tail. Inputs below 32 bytes use the existing word fold.

Masked `Array.get` reads remain. These measurements do not depend on unchecked reads or a fix for bendlang/bend#1936. `check.bend` compares every length from 0 through 257 with a bitwise reference, with two byte patterns and non-zero padding beyond the logical input.

### Short-call overhead trials

M4 Pro, macOS, Bend 2.0.40, 2026-11-24. The baseline is `hash` 0.3.2.2 at commit `bcf3678`. Build each variant with `bend hash/bench/bench.bend -o hash/bench/out/<variant>` from the repo root. Each trial runs twelve baseline / candidate pairs in fresh processes. Order alternates AB and BA. Each process runs the unchanged benchmark above, including the other hashes. Only one process runs at a time. All 48 runs retain CRC checksums `b99c61cb` and `cecee288`.

Two candidates target the short path without changing the long path:

- **Aligned tail:** keep `wfrom` and `crc.word`, but skip `bytewise.rest` when `len & 3` is zero. Return the buffer and accumulated CRC directly before `crc.fin`. Other lengths keep the existing byte tail.
- **Fused short loop:** replace the generic word fold with a CRC-specific loop. Carry the next word and read ahead as before. At zero words, call `bytewise.last` and `crc.fin` inside the loop, rather than return through `bytewise.rest` and finalize outside the fold.

Times are medians in ms. Wins count pairs in which the candidate is faster.

| trial | variant | crc32 | crc32_short | long wins | short wins |
|---|---|---:|---:|---:|---:|
| aligned tail | baseline | 4.278688 | 0.372479 | — | — |
| aligned tail | candidate | 4.290667 | 0.373208 | 6/12 | 3/12 |
| fused short loop | baseline | 4.241979 | 0.358854 | — | — |
| fused short loop | candidate | 4.214000 | 0.365437 | 7/12 | 6/12 |

The individual paired times follow. Odd pairs run baseline first; even pairs run candidate first.

| trial | pair | baseline long | candidate long | baseline short | candidate short |
|---|---:|---:|---:|---:|---:|
| aligned tail | 1 | 4.982583 | 4.426042 | 0.396000 | 0.357750 |
| aligned tail | 2 | 4.260834 | 4.368167 | 0.355042 | 0.368833 |
| aligned tail | 3 | 4.183000 | 4.363875 | 0.361042 | 0.375625 |
| aligned tail | 4 | 5.073125 | 4.201542 | 0.355208 | 0.367000 |
| aligned tail | 5 | 4.185375 | 4.285375 | 0.424083 | 0.434292 |
| aligned tail | 6 | 4.386291 | 4.295959 | 0.410500 | 0.357583 |
| aligned tail | 7 | 4.373083 | 4.241708 | 0.382000 | 0.365542 |
| aligned tail | 8 | 4.088500 | 4.312625 | 0.341750 | 0.383333 |
| aligned tail | 9 | 4.296541 | 4.159459 | 0.367458 | 0.382916 |
| aligned tail | 10 | 4.213834 | 4.407459 | 0.329125 | 0.370791 |
| aligned tail | 11 | 4.104583 | 4.223334 | 0.390792 | 0.403958 |
| aligned tail | 12 | 4.345041 | 4.217209 | 0.377500 | 0.378250 |
| fused short loop | 1 | 4.602917 | 4.462167 | 0.368042 | 0.365958 |
| fused short loop | 2 | 4.260709 | 4.389459 | 0.387375 | 0.337292 |
| fused short loop | 3 | 4.238833 | 4.160000 | 0.352916 | 0.346666 |
| fused short loop | 4 | 4.182666 | 4.169084 | 0.355333 | 0.370375 |
| fused short loop | 5 | 4.231833 | 4.253292 | 0.350791 | 0.364917 |
| fused short loop | 6 | 4.196417 | 4.210833 | 0.357750 | 0.355625 |
| fused short loop | 7 | 4.245125 | 4.175750 | 0.364042 | 0.398041 |
| fused short loop | 8 | 4.291542 | 4.206042 | 0.359958 | 0.379458 |
| fused short loop | 9 | 4.182750 | 4.217167 | 0.413625 | 0.385708 |
| fused short loop | 10 | 4.377875 | 4.156583 | 0.372959 | 0.344666 |
| fused short loop | 11 | 4.339417 | 4.283209 | 0.333708 | 0.364500 |
| fused short loop | 12 | 4.194375 | 4.229375 | 0.353750 | 0.385083 |

Neither candidate gives a reliable short-input gain or reaches 0.3 ms. Both are discarded. The generated C already uses scalar CRC state and constant table reads; the word loop allocates no per-word objects. Skipping the empty tail and folding finalization into the loop do not establish a remaining call-overhead bottleneck.

The production implementation stays unchanged. `scripts/check.sh hash` and `scripts/native-check.sh hash` pass after discarding the candidates. They include CRC laws and the reference checks for lengths 0 through 257, two byte patterns, and dirty padding. These results close this experiment without claiming the 0.3 ms target.

## The calls

| language | calls |
|---|---|
| Bend | `Hash.crc32`, `adler32`, `fnv1a32`, `fnv1a64`, `xxh32`, `xxh64`, `siphash13`, `siphash24` on `Bytes` |
| C | zlib `crc32` and `adler32`; libsodium `crypto_shorthash_siphash24` |
| Rust | `std::hash::DefaultHasher::new()`, which is SipHash-1-3 with a zero key |
| Bun | `Bun.hash.crc32`, `adler32`, `xxHash32`, `xxHash64` |
| Node | `zlib.crc32` |
| Python | `zlib.crc32` and `zlib.adler32`; `hash(bytes)` under `PYTHONHASHSEED=0`, which is SipHash-1-3 with a zero key |

No language here has FNV-1a in its standard library or in one very popular library, so the FNV rows are Bend only; the laws check those against the published vectors. C, Rust, and Python have no xxHash without a third-party package, and Rust's standard library has no CRC-32 or Adler-32.

SipHash-2-4 uses libsodium in C. The other standard libraries here do not expose SipHash-2-4 with a chosen key, so those cells are omitted.

## Caveats

- Adler-32 uses scalar word updates. CRC-32 reads a table per byte plus eight nibble lookups per braided block. The native zlib calls remain faster on long inputs.
- Bend has no native 64-bit word. The general multiply for xxHash64 uses four 16-bit products and two cross products.
- Python's `hash` and Rust's `DefaultHasher` fix the key at zero here. They are not APIs for a chosen key.
- Bend times itself with `Time.mono`, a nanosecond clock.
- These are micro-benchmarks on one machine.
