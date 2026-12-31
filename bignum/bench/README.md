# BigInt benchmark

Run `python3 run.py` from this directory. It reports the best of three runs per operation. Pass a count for more runs, e.g. `python3 run.py 5`. Each sample starts a new process so that allocations from one operation do not affect the next. The runner rejects missing results and checksum mismatches.

You need `bend`, `cc`, `cargo`, `bun`, `node`, `python3`, and OpenSSL 3 (`brew install openssl@3`; set `OPENSSL_PREFIX` if it is not at `/opt/homebrew/opt/openssl@3`). Binaries go to `out/`.

## Inputs

The runner passes the same two decimal strings to every program:

- X = `12345678901234567890123456789012345678901234567890123456789012345678901234567`
- Y = `170141183460469231731687303715884105727`

Each program parses its operands before starting the clock. The timed loop repeats one operation and sums the indicated values. The checksum cost is included: `% 10000` is a single limb lookup in Bend but requires arithmetic in the other languages.

| Operation | Repetitions | Work per iteration | Checksum |
|---|---:|---|---:|
| mul | 20,000 | Multiply X by Y and take the last four decimal digits | 104180000 |
| div | 5,000 | Divide X by Y and take the last four digits of both quotient and remainder | 87855000 |
| read | 60,000 | Parse the text of X and take the last four digits | 274020000 |
| show | 120,000 | Format X in decimal and take the first character code | 5880000 |

Bend uses `BigInt` from `../bigint.bend`, C uses OpenSSL `BIGNUM`, Rust uses `num-bigint` 0.4 `BigUint`, Python uses `int`, and Bun and Node use `BigInt`. JavaScript needs separate `/` and `%` operations to compute both division results.

## Results

Apple M4 Pro, macOS, 2026-12-31. Bend 2.0.40, Apple clang 21.0.0 with OpenSSL 3.6.5, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Best elapsed time in milliseconds for each complete loop, three samples each.

| variant | mul ms | div ms | read ms | show ms |
|---|---:|---:|---:|---:|
| C | 0.518 | 0.383 | 8.584 | 66.569 |
| Rust | 0.724 | 0.493 | 7.310 | 15.776 |
| Bun | 1.166 | 0.502 | 6.586 | 24.863 |
| Node | 1.932 | 1.326 | 7.329 | 16.708 |
| Python | 2.964 | 1.146 | 10.887 | 23.250 |
| Bend | 14.068 | 10.905 | 50.960 | 108.799 |

The previous Bend version took 46.599, 24.088, 62.093 and 108.311 ms respectively.
The array division trial alone took 7.021 ms. The shipped code also checks the
quotient and remainder by multiplication and falls back to list division on a
failed check. No law proves that the trial never falls back.

For 16 decimal digits divided by 8, division took 1.932 ms (previously 1.951).
Multiplication took 2.546 ms (previously 3.671). Showing the 16-digit number took
21.591 ms instead of 23.675. For the full input, constructing the output string
still requires one list cell per character.
