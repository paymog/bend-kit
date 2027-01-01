# Time benchmark

This times RFC 3339 formatting and parsing in separate processes. Each parser gets its input before the timer starts.

## Run

```sh
python3 run.py      # 3 runs per operation and variant, best time
python3 run.py 5    # 5 runs
```

You need `bend`, `cc`, `cargo`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. The run takes about 15 seconds. It exits non-zero if a build fails, or if two programs disagree on the checksum.

## The input

N = 4096 instants, whole seconds, from t = -2208988800 (1900-01-01T00:00:00Z) in steps of 3155761 s, so they span 1900 to 2309 and include instants before the epoch. The format run writes `YYYY-MM-DDTHH:MM:SSZ` and sums the text's byte values. The parse run sums the Unix seconds as a wrapping `u32`.

| language | format | parse |
|---|---|---|
| Bend | `Time.rfc3339` | `Time.rfc3339.parse` |
| C | `gmtime_r`, `strftime` | `strptime`, `timegm` |
| Rust | chrono 0.4.45 `to_rfc3339_opts(SecondsFormat::Secs, true)` | `DateTime::parse_from_rfc3339` |
| JavaScript | `Date.prototype.toISOString`, with `.000Z` cut to `Z` | `Date.parse` |
| Python | `datetime.strftime` | `datetime.fromisoformat` |

Rust's standard library has no calendar, so the Rust side uses chrono.

## Results

M4 Pro, macOS, 2026-12-30. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Best of five runs.

| variant | format ms | parse ms |
|---:|---:|---:|
| C | 1.987 | 11.718 |
| Rust | 0.138 | 0.089 |
| Bun | 1.199 | 0.489 |
| Node | 5.473 | 0.543 |
| Python | 6.422 | 0.759 |
| Bend | 1.355 | 0.588 |

Every program prints 4481438 for format and 1868462080 for parse.

## TZif parse (2026-12-27)

CPU cycles for one `tzif.parse` of the 3,552-octet America/New_York file, from `/usr/bin/time -l`, best of five runs. The cost to build the input (78,000 cycles) is taken off.

| version | cycles | gain |
|---|---:|---:|
| time 0.5.0.0, over a `String` copy | 632,522 | 1.0x |
| time 0.6.0.0, over `Bytes` | 104,810 | 6.0x |

The two versions agree on 2,329 cut or corrupted copies of six zone files. Version 0.5.0.0 crashed on 71 more, each with a false header count. Version 0.6.0.0 gives `None` for these.

## Reading it

- The calendar math runs on `U32`. The seconds are an `Int.I64`, two `U32` halves. With the bit-list `I64` of `int` 0.2.0.0, a trip took 254.69 us.
- Formatting splits seconds into days and a remainder with one signed 64-bit division. Parsing uses multiplication instead.
- C parsing uses macOS libc (`strptime`, `timegm`); it was not profiled.

## Caveats

- Bend times itself with `Time.mono`, a nanosecond clock.
- One machine, one thread.
