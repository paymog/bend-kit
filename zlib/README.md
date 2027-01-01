# zlib

DEFLATE, gzip, and zlib over `Bytes`, plus native gzip, zstd, and brotli.

```bend
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-zlib@0.8.5.0/zlib.bend as Zlib
import bend-kit-zlib@0.8.5.0/native.bend as Native
```

The codec takes and gives `Bytes.Bytes`. `zlib.bend` imports `bend-kit-bytes@0.4.6.0`, `bend-kit-bits@0.5.4.0`, and `bend-kit-hash@0.4.6.0`. It imports no foreign effects. `LAWS.bend` and `PROOF.bend` use only this pure graph. `publish.bend` bundles both modules for the hub.

## Pure

`deflate`, `gzip`, and `zlib` compress. `inflate`, `gunzip`, and `unzlib` return `None` when the input is truncated or malformed. `gunzip` also checks CRC-32 and ISIZE, and `unzlib` checks Adler-32.

`LAWS.bend` states the round trips for canonical input buffers smaller than 64 MiB. The gzip and zlib laws also show that a trailer with the wrong checksum (or gzip ISIZE) is rejected. Separate laws prove rejection of a reserved first DEFLATE block type and a cut-short trailer on a gzip member with no header flags. The proofs do not cover native effects.

Non-overlapping inflate matches copy whole packed words after at most three alignment bytes. Overlapping matches keep the forward byte loop.

The encoder uses lazy matching with a 32 KiB window and up to 32 hash-chain candidates. It splits the input into 32 KiB blocks and picks fixed or dynamic Huffman codes by their encoded bit cost. Trees have at most 15 bits per code. `gunzip` decodes every gzip member and joins the outputs, as `gzip -d` does. It rejects bytes after a member that do not start another member.

Dynamic headers trim unused trailing lengths and encode repeated lengths with RFC 1951 symbols 16–18. Their code-length alphabet uses at most seven bits per code. Block selection includes every header bit.

Before a dynamic block goes out, the encoder builds its decode tables with `Bits.Huff.from_lens`, the call `inflate` makes on the same lengths, and checks that every code it writes, the header's run codes included, decodes to its symbol whatever bits follow. A block that fails goes out with fixed codes. The round-trip proof rests on this check, so it needs no proof of `from_lens`. The check costs about 1% of deflate time on the bench.

`inflate` grows its output by putting the buffer beside zero subtrees of its size, so no byte moves.

When lazy lookahead finds a longer match, the next encoder step reuses that match. It still inserts the position and compares the following match. This removes a repeated chain search without changing the output.

## Native

Import `native.bend` for native calls. They return `IO` and fail with `(errno, message)`:

```bend
def gz(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  Native.libz.gzip(b)
```

| def | does | library | override |
|---|---|---|---|
| `libz.inflate(max, b)` | gzip (every member), zlib, or raw DEFLATE, picked from the first two bytes | `libz` | `BEND_LIBZ` |
| `libz.inflate.raw(max, b)` | one raw DEFLATE stream; trailing or cut input fails | `libz` | `BEND_LIBZ` |
| `libz.gzip(b)` | one gzip member at level 6 | `libz` | `BEND_LIBZ` |
| `zstd(max, b)` | Zstandard frames (RFC 8878) | `libzstd` | `BEND_LIBZSTD` |
| `brotli(max, b)` | Brotli (RFC 7932) | `libbrotlidec` | `BEND_LIBBROTLIDEC` |

A decoder fails with `EFBIG` when its output passes `max` bytes. A missing library is `ENOENT`.

`inflate.new`, `brotli.new`, and `zstd.new` open a streaming `Decoder`. `dec.push(d, max, b)` feeds it one chunk and returns that chunk's output; `max` caps that call, not the whole stream. `dec.finish(d)` checks the end marker and releases the decoder, so call it even after a failed push.

The `.words` defs are the effect boundary: packed `(len, Array<U32>)`. Call the `Bytes` defs above instead.
