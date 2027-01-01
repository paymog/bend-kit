# CSV benchmark

This times `Csv.parse` and `Csv.encode` on one fixed document, in Bend, Rust, and Python.

## Run

```sh
python3 run.py          # best of 3 runs per op and language, 20000 rows
python3 run.py 5        # 5 runs
python3 run.py 1 50     # 1 run on 50 rows; check this first after a change
```

You need `bend`, `cargo`, and `python3`. `run.py` writes the input to `out/doc.csv` and the binaries to `out/`, which git ignores. It exits non-zero if a build fails, or if two languages print different checksums for one op.

## Input

`run.py` writes 20000 rows of five fields with Python's `csv.writer` (CRLF line ends, quotes only where needed): 664,194 bytes. The third field cycles through plain text, a comma, doubled quotes, an embedded CRLF, and an empty field, so a fifth of the rows need each kind of quoting.

Each operation runs in a fresh process. `parse` starts from the file's bytes and ends with all rows in memory. For `encode`, `run.py` also writes `out/rows` with unquoted fields separated by byte 31 and rows by byte 30. Neither byte occurs in these fields. Each program splits that file before timing the encoder, so it never runs the CSV parser first. Python's timed CSV calls include decoding or encoding as Latin-1, one code point per octet.

After each timer stops, the program computes `h = h*31 + c` from zero in wrapping u32. For parse, it hashes the fields with byte 31 after each field and byte 30 after each row (`857364549`). For encode, it hashes the output bytes (`2570572469`).

## Results

M4 Pro, macOS 27.2.1, 2026-12-31. Best of five runs. Times are in ms; `Nx` is the multiple of the fastest variant for that op.

| op | Rust | Python | Bend |
|---|---:|---:|---:|
| parse | 1.5 (1.0x) | 7.4 (4.8x) | 4.4 (2.9x) |
| encode | 0.548 (1.0x) | 6.005 (11.0x) | 4.647 (8.5x) |

Versions: Bend 2.0.40, Rust 1.100.1 with `csv` 1.4.0, Python 3.15.2.

## The calls

| language | parse | encode |
|---|---|---|
| Bend | `Csv.parse` | `Csv.encode` |
| Rust | `csv::ReaderBuilder` (no headers, flexible), `byte_records` | `csv::WriterBuilder` with `Terminator::CRLF`, `write_byte_record` |
| Python | `csv.reader` over `io.StringIO` | `csv.writer(lineterminator="\r\n").writerows` |

C and JavaScript are left out. Their standard libraries have no CSV codec.

## Caveats

- `Csv.encode` copies each run into one output buffer. Short runs at unaligned offsets still use byte copies.
- Bend uses `Time.mono` rather than rounding the clock to whole milliseconds. `Csv.encode` consumes its input rows as it builds the output. There is no separate row-list release before the timer stops. A split timing measured 2.8 ms to build the pieces and 2.0 ms to emit them.
- These are micro-benchmarks on one machine.
