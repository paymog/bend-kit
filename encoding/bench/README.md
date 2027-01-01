# Encoding benchmark

This times UTF-8 encode and decode (`encoding`) and hex encode and decode (`Bytes.to_hex` and `Bytes.from_hex`) on one fixed input, in Bend and in C, Rust, JavaScript (Bun and Node), and Python.

## Run

```sh
python3 run.py      # 3 runs per operation and variant, best
python3 run.py 5    # 5 runs
```

You need `bend`, `clang`, `pkg-config`, libsodium, `cargo`, `bun`, `node`, and `python3`. `run.py` finds libsodium through `pkg-config`; set `PKG_CONFIG_PATH` for a non-default install. Cargo fetches the Rust `hex` crate at the version pinned in `rs/Cargo.lock`. Binaries go to `out/`, which git ignores. The run takes about 20 seconds. It exits non-zero if a build fails, or if two languages print different checksums for one op.

## Input

The seed is `Hello é Ω € 中 😀\n`: 16 code points, 25 UTF-8 bytes, with 1-, 2-, 3-, and 4-byte sequences. Each program repeats it 2^18 times:

| op | input | output |
|---|---|---|
| `utf8_encode` | text, 4,194,304 code points | 6,553,600 bytes |
| `utf8_decode` | those 6,553,600 bytes | 4,194,304 code points |
| `hex_encode` | those 6,553,600 bytes | 13,107,200 hex digits |
| `hex_decode` | those 13,107,200 hex digits | 6,553,600 bytes |

Each operation runs in a fresh process. The program builds its input before timing the selected operation. After the timer stops, it prints a checksum of the output: `h = h*31 + x` over the bytes or code points, in wrapping u32, plus the length. The checksums are `2586050560`, `2599682048`, `4003201024`, and `2586050560`, in table order.

## Results

M4 Pro, macOS 27.2.1, 2026-12-30, `encoding` 0.6.3.0 and `bytes` 0.4.2.0. Best of three runs (`python3 run.py 3`). Times are in ms; `Nx` is the multiple of the fastest variant for that op.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| utf8_encode | 6.0 (2.1x) | 2.9 (1.0x) | 2.9 (1.0x) | 7.0 (2.4x) | 3.9 (1.3x) | 27.5 (9.4x) |
| utf8_decode | 7.9 (2.0x) | 4.9 (1.2x) | 4.0 (1.0x) | 4.1 (1.0x) | 5.4 (1.3x) | 19.8 (5.0x) |
| hex_encode | 4.5 (5.0x) | 16.2 (18.1x) | 0.9 (1.0x) | 0.9 (1.0x) | 1.0 (1.1x) | 37.2 (41.6x) |
| hex_decode | 10.7 (7.7x) | 16.7 (12.1x) | 1.4 (1.0x) | 3.7 (2.7x) | 3.8 (2.7x) | 81.5 (58.9x) |

`encoding` 0.2.1.0 kept octets as a `String`, one list cell per byte, and built each output reversed. On the same machine its Bend times were 68, 47, 135, and 83 ms. The move to `Bytes` made UTF-8 encode 2.4x faster and decode 1.5x faster. Hex encode is 2.5x faster because `Bytes.to_hex` reads a packed buffer. Hex decode did not change, because hex digits are still a `String` on the way in.

`encoding` 0.6.1.0 decodes faster because the finished list has one owner. Before, the last step used the list twice, so each cell became shared and cost more to read. This table gives CPU cycles for one call: build the bytes, decode them, and count the result.

| input | 0.6.0.0 | 0.6.1.0 |
|---|---:|---:|
| 256 ASCII characters | 12,031 | 6,820 |
| 256 characters of one to three octets | 13,036 | 8,003 |
| 128 CJK characters | 7,936 | 4,791 |

Reading four octets at a time did not speed up ASCII and slowed down other text. On the mixed input above, changing the output from a reversed list to chunks cut the isolated decode time from 29.2 ms to 19.8 ms.

Versions: Bend 2.0.40, Apple clang 21.0.0, libsodium 1.0.22, rustc 1.100.1, hex crate 0.4.3, Bun 1.4.4, Node 24.22.1, Python 3.15.2.

## The calls

| language | UTF-8 encode | UTF-8 decode | hex |
|---|---|---|---|
| Bend | `Enc.utf8.encode` to `Bytes` | `Enc.utf8.decode` from `Bytes` | `Bytes.to_hex`, `Bytes.from_hex` |
| C | `wcsrtombs` from `wchar_t[]` | `mbsrtowcs` to `wchar_t[]` | libsodium `sodium_bin2hex`, `sodium_hex2bin` |
| Rust | `Vec<char>` collected into a `String` | `String::from_utf8_lossy`, then collected into `Vec<char>` | hex crate `hex::encode`, `hex::decode` |
| JavaScript | `TextEncoder.encode` | `TextDecoder.decode` | `Buffer` `toString("hex")` and `Buffer.from(s, "hex")` |
| Python | `str.encode` | `bytes.decode("utf-8", "replace")` | `bytes.hex`, `bytes.fromhex` |

C and Rust have no hex codec in their standard libraries, so C uses libsodium and Rust uses the `hex` crate. Rust builds through Cargo with `-C target-cpu=native` on the bench crate. `bench.ts` uses `Buffer`, which is in the Node standard library and in Bun, but not in ECMAScript itself.

## Caveats

- Bend octets are packed `Bytes`, but Bend text is a `String`: a list, one cell per code point or hex digit. The other languages use flat buffers for both.
- The outputs are not all the same shape. C and Rust decode to UTF-32 arrays, JavaScript to a UTF-16 string, and Python to its compact `str`. Bend stores code points in 256-element chunks, then reads them backwards to build a list in order. This uses four extra bytes per code point plus chunk overhead, but avoids reversing a linked list.
- C's `mbsrtowcs` fails on malformed input. The others substitute U+FFFD. The input is valid UTF-8, so this does not change the work here.
- libsodium's hex codec runs in constant time for a given length, so it does not leak secret bytes through timing. The other hex codecs make no such promise.
- Bend times itself with `Time.mono`, a nanosecond clock.
- These are micro-benchmarks on one machine.
