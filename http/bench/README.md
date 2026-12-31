# HTTP benchmarks

## Codec

`bench.*` and `rs/` time the HTTP/1.1 codec with no socket: parse one fixed request and one fixed response, and encode one of each. Bend runs against C, Rust, JavaScript (Bun and Node), and Python.

### Run

```sh
python3 run.py      # best of 3 runs per operation and variant
python3 run.py 5    # best of 5, as in the table below
```

You need `bend`, `clang`, `llhttp` (`brew install llhttp`), `cargo`, `bun`, `node`, and `uv`. Cargo fetches `httparse` and `uv` fetches `h11` on the first run. Binaries go to `out/`, which git ignores. The run takes about 30 seconds. It exits non-zero if a build fails, or if two languages print different checksums for one op.

### Input

Each op runs 20,000 times on one message:

| op | message |
|---|---|
| `serve_req` | the `parse_req` message as one packed socket piece, through the server's stream parser `Pure.sv.step` |
| `parse_req` | a 451-byte `POST` with 9 browser-like headers and a 26-byte JSON body |
| `fetch_res` | the `parse_res` message as one packed socket piece, through the client's stream parser `Pure.rv.step` |
| `parse_res` | a 252-byte `200` with 6 headers and a 34-byte JSON body |
| `encode_req` | a `POST` with 3 caller headers and the 26-byte body, 222 bytes out |
| `encode_res` | a `200` with 4 caller headers and the 34-byte body, 200 bytes out |

The parse checksum sums, over every message, the method and target lengths (for a request) or the status code (for a response), plus name length + value length + 1 per header, plus the body length. Bend's encoders add `host`, `connection`, and `content-length`, so the other encoders get the same headers. h11 moves `host` first, so the encode checksum sums a hash per line (`h = h*31 + c`, u32) and does not depend on line order. It adds the total output length. The checksums are `8200000`, `8200000`, `8300000`, `8300000`, `954665139`, and `4171655946`, in table order.

### Results

M4 Pro, macOS 27.2.1, 2026-12-31, HTTP 0.50.6.0. Best of seven runs, in ms for 20,000 messages. Each operation starts in a fresh process in every language. `Nx` compares with the fastest variant for that operation. The other parsers have one row of times, shown on both request rows and on both response rows.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| serve_req | 3.7 (1.4x) | 2.6 (1.0x) | 13.6 (5.2x) | 21.9 (8.4x) | 421.6 (162.2x) | 35.6 (13.7x) |
| parse_req | 3.7 (1.4x) | 2.6 (1.0x) | 13.6 (5.2x) | 21.9 (8.4x) | 421.6 (162.2x) | 110.6 (42.6x) |
| fetch_res | 2.3 (1.1x) | 2.1 (1.0x) | 10.4 (5.0x) | 17.7 (8.4x) | 298.0 (141.9x) | 19.3 (9.2x) |
| parse_res | 2.3 (1.1x) | 2.1 (1.0x) | 10.4 (5.0x) | 17.7 (8.4x) | 298.0 (141.9x) | 67.8 (32.3x) |
| encode_req | n/a | n/a | n/a | n/a | 288.8 (15.3x) | 18.9 (1.0x) |
| encode_res | n/a | n/a | n/a | n/a | 241.3 (15.1x) | 16.0 (1.0x) |

Versions: Bend 2.0.40, Apple clang 21.0.0 with llhttp 9.4.4, rustc 1.100.1 with httparse 1.10.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2 with h11 0.16.0.

The String parsers pack the head directly from the input, leaving the body in place. The response parser checks the status token for interim responses without splitting every header line. The encoders count sanitized fragments and write them into one packed head buffer. In the same isolated harness, the previous Bend codec took 281.5 and 276.0 ms to parse and 90.8 and 69.9 ms to encode (request, response).

`serve_req` and `fetch_res` read a packed buffer and count the packed field lengths, as the other parsers do. `parse_req` and `parse_res` start from a `String`, one cell per octet, and build every header name and value. No client or server path does that.

### HTTP 0.50.6.0

One pass over the parsed fields now counts and reads the ones that the framing rules use: `host`, `content-length`, `transfer-encoding`, and `expect`. Before, each rule searched the whole list, about eight times for one request. A lookup compares a name inside its block and builds no `String`.

| op, ms, packed input | http 0.50.4.0 | http 0.50.5.0 | http 0.50.6.0 |
|---|---:|---:|---:|
| serve_req | 72.6 | 64.5 | 35.6 |
| fetch_res | not measured | not measured | 19.3 |

`fetch_res` took 29.1 ms with the shared name compare alone, 22.7 ms with the one pass, and 19.3 ms with the word scan too.

In a profile of `serve_req`, 25% of the samples are in the field scan and the head copy, 30% free the parsed request, and 12% look for the blank line.

### HTTP 0.50.5.0

With the input packed before timing, `serve_req` fell from 72.55 to 64.46 ms for 20,000 requests (best of five, checksum 8200000). The scanner reads a whole word when the end of the value is known, no line break or colon intervenes, and the first byte is not whitespace. Otherwise it reads one byte.

### HTTP 0.50.1.0

M4 Pro, macOS arm64, 2026-12-27, Bend 2.0.40. CPU cycles for one message, from `/usr/bin/time -l`, best of five runs. The cost of making the input `Bytes` is subtracted, and no checksum is taken, so these figures are lower than the ones below.

| op | http 0.50.0.0 | http 0.50.1.0 | gain |
|---|---:|---:|---:|
| serve_req | 17,476 | 14,900 | 1.17x |
| fetch_res | 8,228 | 6,918 | 1.19x |
| parse_req | 29,951 | 29,007 | 1.03x |
| parse_res | 42,140 | 41,291 | 1.02x |

A lookup such as `header` or `has_header` opened each field twice, and one request does about eight lookups on a shared list. A lookup now opens each field once.

The byte-at-a-time field scan took 2,564 cycles for 451 octets of `serve_req`, or 5.7 cycles per octet. The rest was spread over many small steps: freeing memory, copying the head, and building the three start-line strings.

### HTTP 0.49.0.0

M4 Pro, macOS arm64, 2026-12-27, Bend 2.0.40. The machine was under heavy load, so this table counts CPU cycles from `/usr/bin/time -l`, not time. Each figure is the best of three runs, in thousands of cycles for one message. Both columns ran on the same machine and day.

| op | http 0.48.0.0 | http 0.49.0.0 | gain |
|---|---:|---:|---:|
| serve_req | 88.0 | 30.6 | 2.9x |
| fetch_res | 41.1 | 16.7 | 2.5x |
| parse_req | 77.5 | 43.2 | 1.8x |
| parse_res | 68.5 | 51.6 | 1.3x |
| encode_req | 29.1 | 11.3 | 2.6x |
| encode_res | 20.4 | 9.2 | 2.2x |

A parsed head is now a list of 32-octet blocks, and each header field is an offset and a length in its block. One backward pass over the byte array finds every field. No map is built, and no string is built until someone reads a value. The checksum reads every name and value as a `String`, which costs about 9 thousand cycles of `serve_req`. Making the input `Bytes` from a `String` costs another 5 thousand. Without both, `sv.step` takes about 17 thousand cycles.

`parse_req` and `parse_res` start from a `String`. No client or server path does that. `serve_req` and `fetch_res` are the paths that the server and the client use.

### HTTP 0.48.0.0

M4 Pro, macOS arm64, 2026-12-25, Bend 2.0.40. Median of three runs, in ms for 20,000 messages. The last column is http 0.47.0.0 on the same machine and day.

| op | C | Rust | Bun | Node | Python | Bend | Bend, 0.47.0.0 |
|---|---:|---:|---:|---:|---:|---:|---:|
| serve_req | n/a | n/a | n/a | n/a | n/a | 415.5 | 861.6 |
| parse_req | 3.8 | 2.4 | 12.6 | 20.6 | 402.6 | 366.0 | 390.5 |
| parse_res | 2.3 | 2.0 | 8.5 | 15.2 | 287.8 | 328.7 | 339.6 |
| encode_req | n/a | n/a | n/a | n/a | 276.5 | 175.6 | 173.2 |
| encode_res | n/a | n/a | n/a | n/a | 236.3 | 133.6 | 130.8 |

The stream parser cut the head at its blank line, and then the codec looked for that blank line again. It also split every header line to read the version. Both extra passes are gone. Most of the remaining time builds the header map.

### HTTP 0.42.0.0 verification

`python3 -B http/bench/run.py 1` passed on arm64 macOS with Bend 2.0.40.
All variants kept checksums `8200000`, `8300000`, `954665139`, and `4171655946`.
Bend times were 407.2 ms, 351.9 ms, 143.1 ms, and 106.1 ms, in table order.
These are single-run codec times, not HTTP/2 throughput measurements.

### HTTP 0.41.0.0 verification

`python3 -B http/bench/run.py 1` passed on arm64 macOS with Bend 2.0.40.
All variants kept checksums `8200000`, `8300000`, `954665139`, and `4171655946`.
Bend times were 408.8 ms, 357.4 ms, 144.9 ms, and 106.8 ms, in table order.
The pure-module split does not change the codec algorithms.


### HTTP 0.39.1.0 verification

`python3 -B http/bench/run.py 1` passed on arm64 macOS with Bend 2.0.38.
All variants kept checksums `8200000`, `8300000`, `954665139`, and `4171655946`.
Bend times were 393.5 ms, 356.4 ms, 143.1 ms, and 107.1 ms, in table order.
This startup change does not change the codec hot path.

### HTTP 0.39.0.0 verification

`python3 -B http/bench/run.py 1` passed on arm64 macOS with Bend 2.0.38.
All variants kept checksums `8200000`, `8300000`, `954665139`, and `4171655946`.
These are single-run codec times in milliseconds, not HTTP/2 throughput measurements.

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| parse_req | 3.8 | 1.6 | 13.3 | 22.3 | 455.3 | 393.3 |
| parse_res | 2.4 | 1.4 | 9.0 | 15.7 | 324.0 | 356.8 |
| encode_req | n/a | n/a | n/a | n/a | 324.4 | 142.1 |
| encode_res | n/a | n/a | n/a | n/a | 280.4 | 108.9 |


### HTTP 0.27.0.0 verification

`python3 http/bench/run.py` from the repository root passed on the arm64 macOS
workstation with Bend 2.0.35. Three-run medians for the unchanged 20,000-message
codec workload were:

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| parse_req | 3.7 | 1.6 | 18.0 | 21.5 | 457.9 | 532.1 |
| parse_res | 2.3 | 1.4 | 12.6 | 16.3 | 323.4 | 442.9 |
| encode_req | n/a | n/a | n/a | n/a | 325.6 | 198.0 |
| encode_res | n/a | n/a | n/a | n/a | 280.8 | 134.2 |

Times are milliseconds, not a transport throughput claim. Matching checksums
were `8200000`, `8300000`, `954665139`, and `4171655946`. The guarded runner
completed in 18.412 seconds; peak sampled descendant RSS was 1,956,240 KiB.
The full receipt is retained in `../limits_verification.json`. No claim of
improvement over historical measurements or Camber application performance is made.

### HTTP 0.28.0.0 verification

`python3 -B http/bench/run.py` passed sequentially in the exclusive compiler slot
on the arm64 macOS workstation with Bend 2.0.35. Three-run medians, in milliseconds
for the same 20,000-message codec workload:

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| parse_req | 3.6 | 1.8 | 17.0 | 20.0 | 446.9 | 525.7 |
| parse_res | 2.3 | 1.5 | 12.5 | 15.0 | 316.9 | 434.3 |
| encode_req | n/a | n/a | n/a | n/a | 317.2 | 195.7 |
| encode_res | n/a | n/a | n/a | n/a | 272.1 | 131.8 |

All six parsers agreed on `8200000` and `8300000`; the available Python/Bend
encoders agreed on `954665139` and `4171655946`. The other encode rows remain n/a.
The guarded run took 17.875 seconds; peak sampled aggregate descendant RSS was
2,466,784 KiB. [`../admission_verification.json`](../admission_verification.json)
keeps the full receipt. These are codec measurements, not admission throughput,
an improvement claim, or Camber application performance.

### HTTP 0.29.0.0 verification

`python3 -B http/bench/run.py` passed all six parser variants and the available
Python/Bend encoders with unchanged checksums `8200000`, `8300000`, `954665139`,
and `4171655946`. Three-run medians in milliseconds for 20,000 messages:

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| parse_req | 3.8 | 1.7 | 17.0 | 20.7 | 451.4 | 525.1 |
| parse_res | 2.3 | 1.4 | 12.1 | 15.6 | 324.4 | 436.0 |
| encode_req | n/a | n/a | n/a | n/a | 318.7 | 195.5 |
| encode_res | n/a | n/a | n/a | n/a | 276.6 | 132.2 |

The guarded command took 18.256 seconds and sampled 2,461,744 KiB aggregate
descendant RSS. Native/JS migrated raw/lifecycle serving benchmark boundaries
also compiled; no application throughput comparison was rerun or claimed.
[`../outcome_verification.json`](../outcome_verification.json) retains full
commands, outputs, and adverse receipts. Historical measurements remain intact.

### HTTP 0.30.0.0 verification

`python3 -B http/bench/run.py` passed sequentially in the exclusive verification
slot. The unchanged checksums were `8200000`, `8300000`, `954665139`, and
`4171655946`. Three-run medians in milliseconds for 20,000 messages:

| op | C | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|---:|
| parse_req | 3.6 | 1.6 | 17.4 | 20.2 | 453.0 | 530.2 |
| parse_res | 2.3 | 1.4 | 12.6 | 15.6 | 317.3 | 439.0 |
| encode_req | n/a | n/a | n/a | n/a | 323.0 | 196.7 |
| encode_res | n/a | n/a | n/a | n/a | 275.8 | 132.6 |

The guarded run took 18.115 seconds and sampled 2,588,464 KiB aggregate
descendant RSS. Native/JS raw and scoped lifecycle boundaries also compiled
and ran ten text dispatches with checksum `2030`; that is a smoke check,
not an application throughput comparison. [`../drain_verification.json`](../drain_verification.json)
retains commands, failures, proof exclusions, and prior regression journals.
Historical performance and failed lifecycle evidence remain unchanged.

### The calls

| language | parse | encode |
|---|---|---|
| Bend | `Pure.parse`, `Pure.parse_res`, `Pure.sv.step`, `Pure.rv.step` | `Pure.encode_req`, `Pure.encode` |
| C | `llhttp_execute` with span callbacks | left out |
| Rust | `httparse::Request::parse`, `httparse::Response::parse`, then the `Content-Length` body slice | left out |
| JavaScript | `HTTPParser.execute` from Node's `_http_common` | left out |
| Python | `h11.Connection.receive_data` and `next_event` | `h11.Connection.send` |

C, Rust, and JavaScript have no HTTP/1.1 message encoder short of a client or server bound to a socket, so they have no encode rows. The JavaScript parser is Node's own llhttp binding. Its module is legacy and not documented, but Node and Bun both ship it.

### Caveats

- httparse reads only the head, so the Rust variant finds `Content-Length` and slices the body itself.
- h11 reads a response only on a connection that has sent a request, and writes one only on a connection that has read one. `bench.py` makes those 20,000 connections before the timer starts.
- C, Rust, and JavaScript reuse one parser. Python makes a connection per message. Bend has no parser state.
- Bend strings are lists, one cell per byte. The others read flat buffers.
- Bend times itself with `Time.mono`, a nanosecond clock.
- These are micro-benchmarks on one machine.


## Network

`fetch16.bend` and `serve16.bend` time a live download and upload in Bend only. They measure the socket and the runtime along with the codec. See the comment at the top of each file.

```sh
bend fetch16.bend -o out/fetch16 && /usr/bin/time -l out/fetch16 http://127.0.0.1:18094/cl
bend serve16.bend -o out/serve16 && out/serve16 &
curl -s -w ' %{time_total}\n' --data-binary @16m.bin http://127.0.0.1:18093/
```

The download server is a local Python `http.server` that sends 12 MiB (byte `i` is `i % 251`), either with `Content-Length` or as 64 KiB chunks. The upload is 16 MiB of random bytes. Each program prints the body length, which is the checksum: `12582912` and `16777216`.

M4 Pro, macOS 26.6.2, Bend 2.0.29, 2026-09-26. Median of 15 downloads and 7 uploads. The time is in-process for a download and `curl` total for an upload. Peak RSS is from `/usr/bin/time -l`.

| run | http 0.15.0.4 | http 0.15.0.5 |
|---|---:|---:|
| download, Content-Length | 8 ms, 31.6 MB | 7 ms, 19.0 MB |
| download, chunked | 10 ms, 31.9 MB | 12 ms, 33.1 MB |
| upload, Content-Length | 7.8 ms, 35.9 MB | 7.9 ms, 35.9 MB |

0.15.0.5 writes a Content-Length response body into one buffer as it arrives. Chunked downloads and uploads take the same code path in both versions, so their differences are noise.

### Stream opens

`streams.bend` opens 200 small streams to one origin and reads each to its end. It runs them first with `Http.open`, which dials a new connection for each stream, as every stream did before `http` 0.37.0.0. Then it runs them with `Http.pool.open` and `Http.pool.stream.close` on one pool. `keepalive.py` is a local Python keep-alive server that answers each `GET` with a 64-byte `Content-Length` body. Each run prints the bytes read, which is the checksum: `12800` for both.

```sh
python3 keepalive.py 18095 &
bend streams.bend -o out/streams && out/streams http://127.0.0.1:18095/
```

M4 Pro, macOS 26.6.2, Bend 2.0.38, 2026-10-23. Median of 5 runs, in ms for 200 streams, over plain HTTP on loopback. TLS would add a handshake to each new connection, so the gap grows over TLS.

| run | ms |
|---|---:|
| new connection each (`open`) | 25.7 |
| one pool (`pool.open`) | 11.5 |

This bench is Bend only, like the other network benches. It compares the two Bend paths.
