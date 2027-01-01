# HTTP/2 framing, HPACK, and client connection benchmarks

Install Python `h2` (which includes `hyperframe` and `hpack`), then run `python3 run.py` with Bend, a C compiler, and `pkg-config`/`libnghttp2` installed. The runner builds in a temporary directory and checks that C, Python, and Bend print the same checksum for each workload.

Each workload runs in a fresh process seven times. The tables show the best time from two runs of the script, including process startup. Bend runs with one worker (`+RTS --threads 1`) because all three loops are sequential.

Framing input: 10,000 copies of a 17-byte PING frame with the ACK flag and opaque data `12345678`. Each parser reads the eight opaque octets. The checksum is the wrapping U32 sum of their two big-endian words: **1321016000**.

| Framing parser | Version | Time (macOS arm64) | Checksum |
|---|---|---:|---:|
| C nghttp2 session | libnghttp2 1.71.0, Apple clang 21.0.0 | 0.0055 s | 1321016000 |
| Python h2/hyperframe | Python 3.15.2, h2 4.4.1, hyperframe 6.2.1 | 0.0497 s | 1321016000 |
| Bend frame codec | Bend 2.0.40 | 0.0054 s | 1321016000 |

HPACK input: 1,000 copies of RFC 7541 C.3.1's first request header block on one persistent decoder. Each parser maintains its dynamic table and sums every decoded name and value octet. The checksum is **5167000**.

| HPACK decoder | Version | Time (macOS arm64) | Checksum |
|---|---|---:|---:|
| C nghttp2 HPACK | libnghttp2 1.71.0, Apple clang 21.0.0 | 0.0059 s | 5167000 |
| Python hpack | Python 3.15.2, hpack 4.2.0 | 0.0394 s | 5167000 |
| Bend HPACK | Bend 2.0.40 | 0.0063 s | 5167000 |

Connection input: one server SETTINGS frame followed by 10,000 PING ACK frames on the same client connection. Each implementation sums the two big-endian words of every acknowledgment. The checksum is **1321016000**.

| Client connection | Version | Time (macOS arm64) | Checksum |
|---|---|---:|---:|
| C nghttp2 session | libnghttp2 1.71.0, Apple clang 21.0.0 | 0.0048 s | 1321016000 |
| Python h2 connection | Python 3.15.2, h2 4.4.1 | 0.0727 s | 1321016000 |
| Bend client connection | Bend 2.0.40 | 0.0051 s | 1321016000 |

The Bend HPACK loop creates a packed `Bytes` input on each iteration because byte buffers are affine. The C and Python loops reuse their input. The framing comparison also includes different layers: nghttp2's stateful session receive API includes the SETTINGS preface and session bookkeeping, Python h2 exposes framing through `hyperframe`, and Bend parses one frame. The Rust `h2` crate keeps its frame module private, and Node's `http2` exposes sessions rather than a raw frame codec.
