# Multipart benchmark

This times `multipart/form-data` encode and decode on one fixed form, in Bend and in Go, JavaScript (Bun and Node), and Python.

## Run

```sh
python3 run.py      # best of 3 runs per operation, each in a fresh process
python3 run.py 5    # 5 runs
```

You need `bend`, `go`, `bun`, `node`, and `python3`. Binaries go to `out/`, which git ignores. The run takes about 10 seconds. It exits non-zero if a build fails, or if two languages print different checksums for one op.

## Input

Boundary `bend-kit-0123456789abcdef0123456789abcdef`, three parts:

| part | headers | body |
|---|---|---|
| `title` | `Content-Disposition` | `hello multipart` |
| `blob` | `Content-Disposition` with `filename="blob.bin"`, `Content-Type: application/octet-stream` | 1,048,576 bytes: `x = x * 1103515245 + 12345` (u32) from `x = 1`, each byte `x >> 24` |
| `note` | `Content-Disposition` | `end` |

The encoded body is 1,048,985 bytes. The blob holds every octet, including CR, LF, and `-`.

Each program builds its input before its timer starts and times only the op. `encode` turns the three parts into the body; its checksum is `h = h*31 + byte` over the body, in wrapping u32, plus its length: `142527152`. `decode` turns the body back into parts, whole; its checksum runs the same hash over each part's name and then its body, plus their total length: `3916597363`.

`stream` times Bend's `Mp.decode.chunks` on the same body in 64 chunks of 16 KiB and a final 409 bytes. Splitting happens before timing. The runner checks its result against `decode`. The other programs do not expose this chunked input in the benchmark.

`small` decodes a form of eight fields, `field0` to `field7` with bodies `value 0` to `value 7`, 1,000 times. Its time includes the checksum of each round, and it prints their sum: `1112706624`.

## Results

M4 Pro, macOS arm64, 2026-12-30, with `bytes` 0.4.3.0. Best of five runs (`run.py 5`). Times are in ms; `Nx` is the multiple of the fastest variant for that op.

| op | Go | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| encode | 0.095 (1.0x) | n/a | n/a | n/a | 0.685 (7.2x) |
| decode | 0.461 (1.2x) | 0.390 (1.0x) | 12.556 (32.2x) | 16.465 (42.2x) | 1.332 (3.4x) |
| stream | n/a | n/a | n/a | n/a | 0.822 (1.0x) |
| small | 5.531 (1.4x) | 4.067 (1.0x) | 40.558 (10.0x) | 548.831 (134.9x) | 27.659 (6.8x) |

Versions: Bend 2.0.40, Go 1.27.4, Bun 1.4.4, Node 24.22.1, Python 3.15.2.

### Delimiter search

The encoder already sizes the output once and copies each body once with `Bytes.concat`. With delimiter validation disabled in a profiling build, encode took 0.209 ms. The shipped code keeps validation and compares the first two delimiter octets without walking the delimiter string at every offset. The decoder uses the same search.

| Bend, ms | bytes 0.4.2.0 | bytes 0.4.3.0 | 0.4.3.0 with the new scan |
|---|---:|---:|---:|
| encode | 1.618 | 1.359 | 0.685 |
| decode | 2.215 | 2.011 | 1.332 |
| stream | 1.677 | 1.285 | 0.822 |
| small | 27.939 | 27.517 | 27.659 |

### Part headers (0.5.2.0)

On 2026-12-27, `small` took 57.8 ms with `multipart` 0.5.1.0. CPU cycles from `/usr/bin/time -l`, best of five runs, with a 17-character boundary:

| call | 0.5.1.0 | 0.5.2.0 | gain |
|---|---:|---:|---:|
| decode of eight short fields, 655 octets | 191,820 | 100,233 | 1.9x |
| parse of one 45-character header line | 16,493 | 6,384 | 2.6x |

`Bool.pick` evaluates both branches. `unesc` dropped three characters three times for each character, and the check after a delimiter walked its whole 64-octet window. Both now run one branch. `trim` no longer builds two reversed copies. Most of the rest is building and freeing `String` cells for each header block.

## The calls

| language | encode | decode |
|---|---|---|
| Bend | `Mp.encode` | `Mp.decode`, one `feed` of the whole body |
| Go | `mime/multipart` `Writer` with `SetBoundary` | `mime/multipart` `Reader.NextPart` and `io.ReadAll` |
| JavaScript | left out | `new Response(body).formData()` |
| Python | left out | `email.parser.BytesParser` with `policy.HTTP`, `iter_parts`, `get_payload(decode=True)` |

C and Rust have no multipart codec in their standard libraries, and neither has one popular library that builds with a bare compiler, so they are left out. Python's standard library has no `form-data` encoder (`cgi` is gone, and `email.mime` writes MIME headers `form-data` does not use). `new Response(FormData)` in JavaScript picks its own random boundary, so its bytes cannot match the others' checksum. Those rows are `n/a`.

## Caveats

- Go's `Writer` puts the same header lines in the same order as `Mp.encode`, which is why the encode checksums agree.
- Bend's encode also scans each body for the delimiter, so a caller's boundary cannot break the body; Go's does not.
- A fresh process includes any first-call warmup in the timed operation.
- Bend times itself with `Time.mono`, a nanosecond clock.
- These are micro-benchmarks on one machine.
