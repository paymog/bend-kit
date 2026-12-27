# Time benchmark

This times an RFC 3339 round trip: format an instant as UTC text, then parse the text back to Unix seconds.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, `cc`, `cargo`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. The run takes about 15 seconds. It exits non-zero if a build fails, or if two programs disagree on the checksum.

## The input

N = 4096 instants, whole seconds, from t = -2208988800 (1900-01-01T00:00:00Z) in steps of 3155761 s, so they span 1900 to 2309 and include instants before the epoch. Each program formats t as `YYYY-MM-DDTHH:MM:SSZ`, parses that text back, and adds the text's byte values and the parsed seconds (as a wrapping `u32`) to the checksum.

| language | format | parse |
|---|---|---|
| Bend | `Time.rfc3339` | `Time.rfc3339.parse` |
| C | `gmtime_r`, `strftime` | `strptime`, `timegm` |
| Rust | chrono 0.4.45 `to_rfc3339_opts(SecondsFormat::Secs, true)` | `DateTime::parse_from_rfc3339` |
| JavaScript | `Date.prototype.toISOString`, with `.000Z` cut to `Z` | `Date.parse` |
| Python | `datetime.strftime` | `datetime.fromisoformat` |

Rust's standard library has no calendar, so the Rust side uses chrono.

## Results

M4 Pro, macOS, 2026-12-23. Bend 2.0.40, Apple clang 21.0.0 (`-O2`), rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Median of five runs.

| variant | trip ms | us per trip | vs fastest |
|---:|---:|---:|---:|
| C | 13.7 | 3.35 | 79.3x |
| Rust | 0.2 | 0.04 | 1.0x |
| Bun | 1.5 | 0.37 | 8.8x |
| Node | 4.6 | 1.13 | 26.7x |
| Python | 8.2 | 2.01 | 47.6x |
| Bend | 4.1 | 1.00 | 23.7x |

Every program prints the checksum 1872943518.

## TZif parse (2026-12-27)

CPU cycles for one `tzif.parse` of the 3,552-octet America/New_York file, from `/usr/bin/time -l`, best of five runs. The cost to build the input (78,000 cycles) is taken off.

| version | cycles | gain |
|---|---:|---:|
| time 0.5.0.0, over a `String` copy | 632,522 | 1.0x |
| time 0.6.0.0, over `Bytes` | 104,810 | 6.0x |

The two versions agree on 2,329 cut or corrupted copies of six zone files. Version 0.5.0.0 crashed on 71 more, each with a false header count. Version 0.6.0.0 gives `None` for these.

## Reading it

- The calendar math runs on `U32`. The seconds are an `Int.I64`, two `U32` halves. With the bit-list `I64` of `int` 0.2.0.0, a trip took 254.69 us.
- C is slower than Bun and Python here. Its time is in macOS libc (`gmtime_r`, `strftime`, `strptime`, `timegm`); it was not profiled.

## Caveats

- Bend times itself with `Time.mono`, a nanosecond clock.
- One machine, one thread.
