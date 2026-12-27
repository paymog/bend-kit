# Integer benchmark

This times arithmetic on each `int` type and compares it against native integers in C and Rust, `int` in Python, and numbers or `BigInt` in JavaScript.

## Run

Run these commands from `int/bench/`.

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
python3 run.py 1 17 1003  # small checksum check for all five ops
```

You need `bend`, `cc`, `rustc`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. The run takes about 30 seconds. It exits non-zero if a build fails, or if two programs disagree on a checksum.

## The ops

The `U64` ops use N = 16384. The 32-bit and narrower ops use N2 = 10^7. `run.py [runs] [N] [N2]` passes both counts to every program. Each count must be between 1 and 4294967295. The defaults do not change when you omit the counts. Use a non-power-of-two N2 so that `u16` and `u8` do not return to their seed.

| op | work | checksum |
|---|---|---|
| `lcg` | `U64`: `x = x * 6364136223846793005 + 1442695040888963407`, N times from x = 1 | the last x |
| `rem` | `U64`: sum of `x mod 1000003` over N dividends | the sum |
| `i32` | `I32`: `x = x * 1664525 + 1013904223` and `acc = acc + x / 1000` (truncating), N2 times from x = 1 | acc |
| `u16` | `U16`: `x = x * 25173 + 13849`, N2 times from x = 1 | the last x |
| `u8` | `U8`: `x = x * 77 + 13`, N2 times from x = 1 | the last x |

All arithmetic wraps. The `rem` dividends are `hi << 32 | lo`, where `hi` and `lo` are two steps of the u32 LCG `s = s*1664525 + 1013904223` seeded with 1. Every program builds that list before it starts the clock. N2 is not a power of two, because 2^k steps of the full-period `u16` and `u8` LCGs return to the seed.

| language | 64-bit | 32-bit and narrower |
|---|---|---|
| Bend | `Int.U64` (two `U32` halves) | `Int.I32`, `Int.U16`, `Int.U8` (a `U32` inside) |
| C | `uint64_t` | `int32_t`, `uint16_t`, `uint8_t` |
| Rust | `u64`, wrapping | `i32`, `u16`, `u8`, wrapping |
| Python | `int`, masked | `int`, masked |
| JavaScript | `BigInt` with `BigInt.asUintN(64, …)` | numbers with `Math.imul`, `\| 0`, and masks |

## Results

M4 Pro, macOS 27.2.0, 2026-12-23. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Median of three runs (`python3 run.py 3`). Times are in ms.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| lcg | 0.016 | 0.016 | 0.702 | 1.329 | 1.976 | 0.097 |
| rem | 0.008 | 0.008 | 0.502 | 0.850 | 1.499 | 3.608 |
| i32 | 10.138 | 10.205 | 11.284 | 11.240 | 3,071.553 | 10.447 |
| u16 | 10.289 | 10.100 | 13.556 | 13.377 | 626.881 | 12.200 |
| u8 | 10.164 | 10.105 | 13.901 | 14.576 | 446.619 | 12.615 |

Every program prints the same checksum:

| op | checksum |
|---|---:|
| lcg | 11190202161140744193 |
| rem | 8184357799 |
| i32 | -1610362603 |
| u16 | 59265 |
| u8 | 129 |

## Reading it

- `I32`, `U16`, and `U8` keep their value in a Base `U32`, which the compiler lowers to a machine integer. They run at about 1 ns per step, level with C and Rust. The first version kept them in `Word(n)`: at N2 = 10^5 it took 3,787 ms for `i32`, 541 ms for `u16`, and 201 ms for `u8`, with the same checksums.
- `U64` holds two `U32` halves. The version before 0.3.0.0 held a list of 64 `Bool` cells: on the same machine it took 1,045 ms for `lcg` and 971 ms for `rem`, with the same checksums.
- `lcg` is mostly fixed cost: 17 steps take as long as 16,384, because the timed region includes the checksum text. One step costs at most 6 ns.
- `rem` divides one bit at a time, 64 steps per remainder, so one costs about 0.2 µs.

## Overflow checks and decimal text

`W64.mul_ov` tested for unsigned overflow with a 64-step division. Since 0.3.1.0 it uses the high halves. This is the best of five runs of 20,000 calls, minus an empty loop, in CPU cycles per call.

| call | 0.3.0.0 | 0.3.1.0 |
|---|---:|---:|
| `W64.mul_ov(False{}, a, 10)` | 878 | 85 |
| `I64.read` of 10 digits | 8,763 | 259 |
| `I64.read` of 19 digits | 16,501 | 457 |

Signed `I64.checked_mul` and `I64.saturating_mul` still divide.

## Caveats

- Bend times itself with `Time.mono`, a nanosecond clock.
- Bend reads the stop time before it prints anything. Integer-to-string checksum formatting remains inside the timed region.
- The small-type loops take their seed from the clock (`one(t)`), so the compiler cannot fold them at build time.
- `rem` walks a prebuilt list, so the timed loop holds no generator state.
- One machine, one thread.
