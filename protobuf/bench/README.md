# protobuf benchmark

Run from the repository root:

```sh
python3 -m venv /tmp/protobuf-venv
/tmp/protobuf-venv/bin/pip install protobuf
PATH=/tmp/protobuf-venv/bin:$PATH /tmp/protobuf-venv/bin/python protobuf/bench/run.py
```

Install `bend`, `protoc`, `protobuf-c`, `pkg-config`, Rust/Cargo, a C compiler, and Bun first. On macOS, `brew install protobuf protobuf-c pkg-config rust` supplies the native tools. The runner installs `protobufjs` in the ignored `out/` folder and builds Rust with `prost`. It does not publish a Bend package.

`bench.proto` defines one message with uint32, a UTF-8 string, packed repeated uint32, double, and bytes. The fixed input has count 150, title `protobuf fixture`, samples 0 through 63, double 1/3, and payload octets 0 through 255. Official Python Protobuf produces the 355-byte fixture.

Each implementation performs 100 decode/encode pairs and sums every encoded octet. The checksum is **3761800**. Bend uses the generated typed codec, not just the untyped wire reader. Its affine loop passes each encoded buffer to the next decode; the other implementations decode the fixed input each time. This fixture has the same encoding in every iteration.

The table is the median of five runs (`run.py 5`, 2026-12-27) on an Apple M4 Pro, macOS arm64. The clock surrounds the loop and checksum, not process startup, schema loading, file reading, or compilation.

| Implementation | Median loop ms | Checksum |
|---|---:|---:|
| Bend | 0.296 | 3761800 |
| C, protobuf-c | 0.056 | 3761800 |
| Rust, prost | 0.096 | 3761800 |
| Python, official Protobuf | 0.139 | 3761800 |
| JavaScript, protobufjs on Bun | 2.569 | 3761800 |

Versions: Bend 2.0.40; protoc 36.2; Apple clang 21.0.0 (`-O2`); rustc 1.100.1 with prost 0.14.4 (Cargo release build); Python 3.15.2 with protobuf 7.37.1; Bun 1.4.4 with protobufjs 7.6.6; protobuf-c 1.5.2. `Cargo.lock` and `package.json` pin the benchmark libraries.

These are small-fixture timings, not a claim about arbitrary message sizes or map workloads. The packed codec is pure Bend. Official native codecs remain faster on sequential byte work.

## Text (2026-12-27)

CPU cycles for one call on 256 ASCII characters, from `/usr/bin/time -l`, best of five runs. The loop also builds the input or counts the output, so the real gains are higher.

| call | protobuf 0.3.0.0 | protobuf 0.4.0.0 | gain |
|---|---:|---:|---:|
| `from_string` | 15,939 | 4,317 | 3.7x |
| `to_string` | 12,498 | 4,549 | 2.7x |

The two versions gave the same result for 60,000 generated inputs, with surrogates, code points above U+10FFFF, and malformed octets among them.

## Packed fields (2026-12-27)

The 64 packed samples took most of the time. Version 0.4.0.0 decoded them to a list of `Value`, unboxed that list through `Result` binds, and reversed it. Version 0.5.0.0 reads and writes the typed list in one pass. CPU cycles for one call on the fixture, from `/usr/bin/time -l`, best of five runs. The cost of the input copy is subtracted.

| stage | 0.4.0.0 | 0.5.0.0 | gain |
|---|---:|---:|---:|
| typed decode | 17,038 | 4,444 | 3.8x |
| typed encode | 8,473 | 3,471 | 2.4x |
| read 64 packed varints | 14,157 | 1,253 | 11.3x |
| write 64 packed varints | 2,066 | 704 | 2.9x |

The loop above went from 0.763 to 0.296 ms on the same machine. About a quarter of the rest is `Bytes.append`, which copies one octet at a time when the target is not word-aligned.
