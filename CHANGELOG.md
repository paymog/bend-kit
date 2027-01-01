# Changelog

Older changes are in the git history. Each package's version is `<pkg>/VERSION`. On merge to `main`, CI publishes `bend-kit-<package>@<VERSION>` unless that version is already on the hub.

The kit is in alpha. A breaking change bumps the second number (`0.3.0.0` to `0.4.0.0`). Do not keep a compatibility shim.

When you change `<pkg>.bend` or `effs/`, raise `VERSION` and add a line here for that package.

## Unreleased

- `commands` 0.8.5.0: import `sqlite` 0.1.2.0.
- `gateway` 0.7.2.0: import `bytes` 0.4.6.0, `cache` 0.5.2.0, `camber` 0.24.1.0, `collections` 0.4.2.0, `hairpin` 0.23.4.0, `http` 0.50.7.0 and `time` 0.6.4.0.
- `migrate` 0.6.4.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0 and `json` 0.9.5.0.
- `runner` 0.26.2.0: import `bytes` 0.4.6.0, `collections` 0.4.2.0, `encoding` 0.6.5.0, `files` 0.6.5.0, `hairpin` 0.23.4.0, `http` 0.50.7.0, `journal` 0.5.4.0, `scheduler` 0.8.2.0, `time` 0.6.4.0 and `webhooks` 0.21.4.0.
- `jwt` 0.23.4.0: import `bytes` 0.4.6.0, `hairpin` 0.23.4.0, `http` 0.50.7.0 and `json` 0.9.5.0.
- `llm` 0.23.4.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0, `hairpin` 0.23.4.0, `http` 0.50.7.0 and `json` 0.9.5.0.
- `oauth2` 0.23.1.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0, `hairpin` 0.23.4.0, `http` 0.50.7.0, `int` 0.3.3.0, `json` 0.9.5.0 and `time` 0.6.4.0.
- `sigv4` 0.22.2.0: import `bytes` 0.4.6.0, `collections` 0.4.2.0, `encoding` 0.6.5.0, `hairpin` 0.23.4.0, `http` 0.50.7.0 and `time` 0.6.4.0.
- `webhooks` 0.21.4.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0, `hairpin` 0.23.4.0, `http` 0.50.7.0, `int` 0.3.3.0 and `time` 0.6.4.0.
- `camber` 0.24.1.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0, `files` 0.6.5.0, `http` 0.50.7.0, `int` 0.3.3.0, `json` 0.9.5.0, `notch` 0.8.4.0, `router` 0.3.2.0 and `time` 0.6.4.0.
- `hairpin` 0.23.4.0: import `bytes` 0.4.6.0, `http` 0.50.7.0, `int` 0.3.3.0, `json` 0.9.5.0 and `time` 0.6.4.0.
- `storage` 0.19.3.0: import `bytes` 0.4.6.0, `collections` 0.4.2.0, `files` 0.6.5.0, `http` 0.50.7.0 and `time` 0.6.4.0.
- `sqlite` 0.1.2.0: add `stmt.step.off`, which steps a statement on a helper thread on native targets, so the program's other IO goes on during a slow query. `stmt.step` is unchanged.
- `archive` 0.9.4.0: import `bytes` 0.4.6.0, `hash` 0.4.6.0 and `zlib` 0.8.5.0.
- `http` 0.50.7.0: import `bytes` 0.4.6.0, `dns` 0.9.4.0, `encoding` 0.6.5.0, `http2` 0.7.4.0, `int` 0.3.3.0, `json` 0.9.5.0, `time` 0.6.4.0 and `zlib` 0.8.5.0.
- `postgres` 0.5.5.0: import `bytes` 0.4.6.0 and `dns` 0.9.4.0.
- `redis` 0.6.4.0: import `bytes` 0.4.6.0 and `dns` 0.9.4.0.
- `stream` 0.6.4.0: import `bytes` 0.4.6.0, `files` 0.6.5.0 and `hash` 0.4.6.0.
- `websocket` 0.6.5.0: import `bytes` 0.4.6.0 and `time` 0.6.4.0.
- `cache` 0.5.2.0: import `collections` 0.4.2.0 and `time` 0.6.4.0.
- `commands` 0.8.4.0: import `bytes` 0.4.6.0, `json` 0.9.5.0 and `sqlite` 0.1.1.1.
- `crdt` 0.3.4.0: import `bytes` 0.4.6.0 and `cbor` 0.5.4.0.
- `f32array` 0.3.4.0: import `bytes` 0.4.6.0 and `files` 0.6.5.0.
- `journal` 0.5.4.0: import `bytes` 0.4.6.0, `files` 0.6.5.0 and `hash` 0.4.6.0.
- `markdown` 0.3.15.0: import `bytes` 0.4.6.0.
- `notch` 0.8.4.0: import `bytes` 0.4.6.0 and `time` 0.6.4.0.
- `planner` 0.9.3.0: import `bytes` 0.4.6.0, `collections` 0.4.2.0, `files` 0.6.5.0, `hash` 0.4.6.0 and `process` 0.8.5.0.
- `protobuf` 0.5.4.0: import `bytes` 0.4.6.0, `encoding` 0.6.5.0, `f64` 0.1.6.0 and `time` 0.6.4.0.
- `regex` 0.12.5.0: import `bytes` 0.4.6.0.
- `scheduler` 0.8.2.0: import `collections` 0.4.2.0 and `time` 0.6.4.0.
- `template` 0.5.4.0: import `bytes` 0.4.6.0 and `encoding` 0.6.5.0.
- `text` 0.3.4.0: import `bytes` 0.4.6.0.
- `zlib` 0.8.5.0: import `bits` 0.5.4.0, `bytes` 0.4.6.0 and `hash` 0.4.6.0.
- `tar` 0.4.4.0 and `multipart` 0.5.6.0: import `bytes` 0.4.6.0.
- `base58` 0.3.4.0: import `bytes` 0.4.6.0.
- `bits` 0.5.4.0: import `bytes` 0.4.6.0.
- `cbor` 0.5.4.0: import `bytes` 0.4.6.0.
- `csv` 0.4.4.0: import `bytes` 0.4.6.0.
- `dns` 0.9.4.0: import `bytes` 0.4.6.0.
- `encoding` 0.6.5.0: import `bytes` 0.4.6.0.
- `files` 0.6.5.0: import `bytes` 0.4.6.0.
- `hash` 0.4.6.0: import `bytes` 0.4.6.0.
- `http2` 0.7.4.0: import `bytes` 0.4.6.0.
- `json` 0.9.5.0: import `bytes` 0.4.6.0 and `f64` 0.1.6.0.
- `process` 0.8.5.0: import `bytes` 0.4.6.0.
- `property` 0.5.4.0: import `bytes` 0.4.6.0.
- `time` 0.6.4.0: import `bytes` 0.4.6.0 and `int` 0.3.3.0.
- `sqlite` 0.1.1.1: database and statement ids no longer run out. After 2^32 - 1 the count starts over and skips the ids in use, so a closed id can be given out again. Before, every later `db.open` or `stmt.prepare` failed with `out of handles`.
- `bytes` 0.4.6.0: import `int` 0.3.3.0.
- `stats` 0.1.10.0: mean is 1.8 times faster and variance 1.15 times: sums stay unpacked between additions. Import `f64` 0.1.6.0.
- `planner` 0.9.2.0: `plan.fast` numbers nodes once and tracks open and finished nodes in arrays.

- `oauth2` 0.23.0.0: parse token replies about four times faster. `Token` now owns its access token as UTF-8 bytes and is no longer copyable.
- `http` 0.50.6.0: read a request head 1.8 times faster: one pass finds every field that the framing rules use.
- `http` 0.50.5.0: scan four header bytes at a time when they cannot change the field boundaries.
- `parse` 0.2.1.0: avoid trying escape parsers on ordinary JSON text and closing quotes.
- `hash` 0.4.5.0: process alternating 16-byte blocks in two chains for CRC-32 on inputs of 128 bytes or more.
- `int` 0.3.3.0: speed up 64-bit remainders by keeping pending division bits in one word.
- `collections` 0.4.2.0: add `AHeap`, an array heap with a single owner. It drains in order and preserves every occurrence.
- `bytes` 0.4.5.0: `find` skips 16 bytes at a time when none can start a match.
- `netip` 0.1.2.0: parse IPv4, IPv6, and CIDR text in one pass.
- `markdown` 0.3.14.0: render HTML faster by scanning runs of text and writing escaped output directly into packed words.
- `f64` 0.1.6.0: divide and read decimal text faster. Use `Parts.add` for running sums that round after each addition.
- `regex` 0.12.4.0: speed up capture searches over runs of the same ASCII character.

- `bignum` 0.1.2.0: speed up integer multiplication, division and decimal parsing.

- `router` 0.3.2.0: index wide groups of literal routes by segment hash and reuse the last segment of plain paths.
- `runner` 0.26.1.0: restore a compacted snapshot in linear time, replay a journal 1.2 times faster, and import the current packages.
- `gateway` 0.7.1.0: answer a guarded HTTP hit 1.5 times faster, and import `cache` 0.5.1.0, `camber` 0.24.0.0, and the other current packages.
- `oauth2` 0.22.3.0: make a PKCE challenge 1.3 times faster, and import `hairpin` 0.23.3.0 and `http` 0.50.4.0.
- `jwt` 0.23.3.0, `llm` 0.23.3.0, `sigv4` 0.22.1.0, `webhooks` 0.21.3.0: import `hairpin` 0.23.3.0, `http` 0.50.4.0, and the other current packages.
- `camber` 0.24.0.0: import `router` 0.3.1.0, which finds a route 2.5 times faster, and the current `http`, `bytes`, and `json`.
- `hairpin` 0.23.3.0, `storage` 0.19.2.0: import `http` 0.50.4.0, `bytes` 0.4.4.0, and the other current packages.
- `migrate` 0.6.3.0: import `bytes` 0.4.4.0, `json` 0.9.4.0, and `encoding` 0.6.4.0.
- `http` 0.50.4.0: encode heads 4 to 5 times faster, parse whole messages 2 to 3 times faster, send a large body without a second copy, and import the current `bytes`, `http2`, `json`, and `url`.
- `archive` 0.9.3.0, `postgres` 0.5.4.0, `redis` 0.6.3.0, `stream` 0.6.3.0, `websocket` 0.6.4.0: import `bytes` 0.4.4.0 and the other current packages.
- `template` 0.5.3.0: escape into packed output faster, and import `bytes` 0.4.4.0 and `encoding` 0.6.4.0.
- `zlib` 0.8.4.0: inflate 5 times faster and deflate 1.5 times faster in pure Bend, and import `bytes` 0.4.4.0, `bits` 0.5.3.0, and `hash` 0.4.4.0.
- `planner` 0.9.1.0: skip repeated map lookups and share the graph index, and import `collections` 0.4.1.0.
- `cache` 0.5.1.0: start and complete a fetch with one tree search each, and import `collections` 0.4.1.0.
- `commands` 0.8.3.0, `crdt` 0.3.3.0, `f32array` 0.3.3.0, `journal` 0.5.3.0, `notch` 0.8.3.0, `protobuf` 0.5.3.0, `regex` 0.12.3.0, `scheduler` 0.8.1.0, `text` 0.3.3.0: import `bytes` 0.4.4.0, `collections` 0.4.1.0, and the other current packages.
- `encoding` 0.6.4.0: decode UTF-8 faster, and import `bytes` 0.4.4.0.
- `csv` 0.4.3.0, `multipart` 0.5.5.0: encode faster, and import `bytes` 0.4.4.0.
- `time` 0.6.3.0: format and parse RFC 3339 timestamps faster, and import `bytes` 0.4.4.0 and `int` 0.3.2.0.
- `stats` 0.1.9.0: fuse the mean and variance folds, select a median without a full sort, and import `f64` 0.1.5.0.
- `http2` 0.7.3.0: split headers and process client frames faster, and import `bytes` 0.4.4.0.
- `base58` 0.3.3.0, `bits` 0.5.3.0, `cbor` 0.5.3.0, `dns` 0.9.3.0, `files` 0.6.4.0, `hash` 0.4.4.0, `json` 0.9.4.0, `process` 0.8.4.0, `property` 0.5.3.0, `tar` 0.4.3.0: import `bytes` 0.4.4.0.
- `bytes` 0.4.4.0: decode hex and base64 faster, and import `int` 0.3.2.0.
- `router` 0.3.1.0: import `url` 0.4.3.0.
- `f64` 0.1.5.0: speed up decimal reading, shortest decimal printing, and square root.
- `int` 0.3.2.0: speed up `U64` and `I64` division, remainder, and radix formatting.
- `bytes` 0.4.3.0: add `push` for single octets and skip the rest of a search window when its first byte differs.
- `bignum` 0.1.1.0: speed up integer multiplication and division by combining limb passes.
- `markdown` 0.3.13.0: render CommonMark and GitHub Flavored Markdown faster by skipping unrelated block and link scans.
- `fmt` 0.1.1.0: print shortest `F32` text faster with fixed-width arithmetic.
- `collections` 0.4.1.0: speed up map lookups and updates and heap pushes and pops.
- `hash` 0.4.3.0: speed up Adler-32 and 64-bit FNV-1a.
- `url` 0.4.3.0: parse origin-form URLs in one pass and encode queries without copying each prefix.
- `router` 0.3.0.0: resolve plain paths faster and skip unmatched prefixes. Breaking: `Table` now takes a segment index. Use `prepare` to build it.
- `netip` 0.1.1.0: parse IP addresses and CIDR prefixes faster by reading octets and hextets without a separate length scan.
- `gateway` 0.7.0.0, `migrate` 0.6.2.0, `runner` 0.26.0.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `jwt` 0.23.2.0, `llm` 0.23.2.0, `oauth2` 0.22.2.0, `sigv4` 0.22.0.0, `webhooks` 0.21.2.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `camber` 0.23.2.0, `hairpin` 0.23.2.0, `storage` 0.19.1.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `archive` 0.9.2.0, `http` 0.50.3.0, `postgres` 0.5.3.0, `redis` 0.6.2.0, `stream` 0.6.2.0, `websocket` 0.6.3.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `cache` 0.5.0.0, `commands` 0.8.2.0, `crdt` 0.3.2.0, `f32array` 0.3.2.0, `notch` 0.8.2.0, `planner` 0.9.0.0, `protobuf` 0.5.2.0, `regex` 0.12.2.0, `scheduler` 0.8.0.0, `template` 0.5.2.0, `text` 0.3.2.0, `zlib` 0.8.3.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `storage` 0.19.0.0: `Index.put` walks the index once for each object. Building the index of 1,313 objects takes 1.70 ms, down from 2.29 ms. Breaking: `Index.put.if` is gone.
- `base58` 0.3.2.0, `bits` 0.5.2.0, `cbor` 0.5.2.0, `csv` 0.4.2.0, `dns` 0.9.2.0, `encoding` 0.6.3.0, `files` 0.6.3.0, `hash` 0.4.2.0, `http2` 0.7.2.0, `json` 0.9.3.0, `multipart` 0.5.4.0, `process` 0.8.3.0, `property` 0.5.2.0, `tar` 0.4.2.0, `time` 0.6.2.0: import `bytes` 0.4.2.0 and its new siblings (#2032).
- `bytes` 0.4.2.0: an append to a buffer whose length is not a multiple of four fills the last word and then copies whole words. Appending 1 MiB takes 0.13 ms, down from 1.60 ms, and 64 octets take 21 ns, down from 121 ns.
- `crypto` 0.2.5.0, `files` 0.6.2.0, `journal` 0.5.2.0, `process` 0.8.2.0, `secp256k1` 0.1.1.0, `sqlite` 0.1.1.0, `wire` 0.4.10.0, `zlib` 0.8.2.0: the C effects copy packed octets a word at a time. SHA-256 of 16 MiB takes 8.8 ms, from 11.1 ms, and a 4 MiB libz inflate takes 3.0 ms, from 3.8 ms (#2020).
- `collections` 0.4.0.0: `Order.string` stops at the first character that differs, so a map with 65,536 short `String` keys takes about 24% less time to fill and to read (#2019). New: `OMap.add` puts a key only when it is absent. Breaking: `Order.string.fin` is gone.
- `gateway` 0.6.0.3, `migrate` 0.6.1.0, `runner` 0.25.1.0: import `bytes` 0.4.1.0 and its new siblings (#1987).
- `jwt` 0.23.1.0, `llm` 0.23.1.0, `oauth2` 0.22.1.0, `sigv4` 0.21.1.0, `webhooks` 0.21.1.0: import `bytes` 0.4.1.0 and its new siblings (#1987).
- `camber` 0.23.1.0, `hairpin` 0.23.1.0, `storage` 0.18.1.0: import `bytes` 0.4.1.0 and its new siblings (#1987).
- `archive` 0.9.1.0, `http` 0.50.2.0, `postgres` 0.5.2.0, `redis` 0.6.1.0, `stream` 0.6.1.0, `websocket` 0.6.2.0: import `bytes` 0.4.1.0 and its new siblings (#1987).
- `cache` 0.4.0.2, `commands` 0.8.1.0, `crdt` 0.3.1.0, `f32array` 0.3.1.0, `journal` 0.5.1.0, `notch` 0.8.1.0, `planner` 0.8.1.0, `protobuf` 0.5.1.0, `regex` 0.12.1.0, `scheduler` 0.7.0.2, `template` 0.5.1.0, `text` 0.3.1.0, `zlib` 0.8.1.0: import `bytes` 0.4.1.0 and its new siblings (#1987).
- `base58` 0.3.1.0, `bits` 0.5.1.0, `cbor` 0.5.1.0, `csv` 0.4.1.0, `dns` 0.9.1.0, `encoding` 0.6.2.0, `files` 0.6.1.0, `hash` 0.4.1.0, `http2` 0.7.1.0, `json` 0.9.2.0, `multipart` 0.5.3.0, `process` 0.8.1.0, `property` 0.5.1.0, `tar` 0.4.1.0, `time` 0.6.1.0: import `bytes` 0.4.1.0 (#1987).
- `bytes` 0.4.1.0: imports `int` 0.3.1.0 (#1987).
- `int` 0.3.1.0: unsigned 64-bit multiply checks overflow from the high halves, not with a division. `I64.read` and `U64.read` take about 35x fewer CPU cycles, and `U64.checked_mul` and `U64.saturating_mul` about 10x (#2007).
- `http` 0.50.1.0: header lookups read each field once. The server parses a request head in 1.17x and the client parses a response head in 1.19x fewer CPU cycles (#2005).
- `storage` 0.18.0.0: preparing, committing, and loading 1,024 files takes 11.2 ms, from 16.0 ms, and committing a directory of 16,000 entries takes 19 ms, from 1,127 ms. Breaking: `Words` holds 15 words per node, in `WsMany` (#1982).
- `jwt` 0.23.0.0: an HS256 verify takes 6.7 µs, from 12.5 µs, and RS256 takes 20.9 µs, from 34.3 µs. Breaking: `Jwt.parse.split` is gone; use `Jwt.parse` (#1981).
- `multipart` 0.5.2.0: a form of short fields decodes in half the time, 57.8 to 28.0 ms for 1,000 forms of eight fields (#1998).
- `protobuf` 0.5.0.0: generated codecs decode packed fields in 3.8x and encode them in 2.4x fewer CPU cycles on the benchmark message. Breaking: `unpack_varint`, `unpack_fixed32`, `unpack_fixed64`, and `pack` replace `packed_decode` and `packed_encode`. Generate your codecs again (#1975).
- `base58` 0.3.0.0: decode takes 8.9x and encode 3.6x fewer CPU cycles. Breaking: the internal digit-list helpers are gone (#1709).
- `bech32` 0.2.0.0: decode takes 17x and encode 22x fewer CPU cycles. Breaking: the internal defs `charset`, `at`, `index`, `gen`, and `state` are gone, and `cut` returns `Tail` (#1709).
- `json` 0.9.1.0: `f64` reads up to 19 significant digits and an exponent from the bytes. Long decimals take 6 to 9 times fewer cycles.
- `encoding` 0.6.1.0: `utf8.decode` takes 1.6x to 1.8x fewer CPU cycles, because the decoded text has one owner (#1997).
- `runner` 0.25.0.0: breaking: headers are `Pure.Headers` from `bend-kit-http` 0.50.0.0. Re-pin `bend-kit-hairpin` to 0.23.0.0, `bend-kit-webhooks` to 0.21.0.0, `bend-kit-scheduler` to 0.7.0.1, `bend-kit-time` to 0.6.0.0 (#1988).
- `gateway` 0.6.0.2: re-pin `bend-kit-http` to 0.50.0.0, `bend-kit-camber` and `bend-kit-hairpin` to 0.23.0.0, `bend-kit-cache` to 0.4.0.1, `bend-kit-time` to 0.6.0.0 (#1988).
- `webhooks` 0.21.0.0: breaking: headers are `Pure.Headers` from `bend-kit-http` 0.50.0.0, not a header map. The helpers `put` and `field.of` are gone (#1988).
- `llm` 0.23.0.0: an OpenAI stream event decodes from its bytes in 1.6x fewer CPU cycles. Breaking: `ev.openai` takes `Bytes`, and headers are `Pure.Headers` (#1988).
- `oauth2` 0.22.0.0, `jwt` 0.22.0.0, `sigv4` 0.21.0.0: breaking: headers are `Pure.Headers` from `bend-kit-http` 0.50.0.0. Re-pin `bend-kit-hairpin` to 0.23.0.0 (#1988).
- `storage` 0.17.0.0: a directory entry decodes from packed words in 5x fewer CPU cycles. Breaking: re-pin `bend-kit-http` to 0.50.0.0, so `http.bend` takes `Pure.Headers`; the text helpers `hex.ok`, `digest.ok`, `unhex`, and `pack` are gone (#1988).
- `camber` 0.23.0.0: breaking: requests and responses hold `Pure.Headers` from `bend-kit-http` 0.50.0.0, not a header map. `number.u32` reads a JSON number from its bytes. Re-pin `bend-kit-json` to 0.9.0.0, `bend-kit-notch` to 0.8.0.0, `bend-kit-time` to 0.6.0.0 (#1988).
- `hairpin` 0.23.0.0: breaking: client and request headers are `Pure.Headers` from `bend-kit-http` 0.50.0.0, not a header map. Re-pin `bend-kit-json` to 0.9.0.0, `bend-kit-time` to 0.6.0.0 (#1988).
- `planner` 0.8.0.0: re-pin `bend-kit-process` to 0.8.0.0 (#1991).
- `http` 0.50.0.0: re-pin `bend-kit-json` to 0.9.0.0, `bend-kit-time` to 0.6.0.0 (#1988).
- `migrate` 0.6.0.0: re-pin `bend-kit-json` to 0.9.0.0 (#1988).
- `notch` 0.8.0.0: re-pin `bend-kit-time` to 0.6.0.0 (#1988).
- `cache` 0.4.0.1, `scheduler` 0.7.0.1: re-pin `bend-kit-time` to 0.6.0.0 (#1988).
- `protobuf` 0.4.0.0: `from_string` takes 3.7x fewer CPU cycles and `to_string` takes 2.7x fewer on 256 ASCII characters. Breaking: the UTF-8 encoder helpers `utf8.encode`, `utf8.push`, and `utf8.width` are gone. Use `bend-kit-encoding`.
- `time` 0.6.0.0: `tzif.parse` reads the packed octets and takes 6x fewer CPU cycles. A false count in a TZif header now gives `None`; before, it could crash the program. Breaking: the `String` helpers `be`, `be32`, `u8`, and `tzif.*` other than `tzif.parse` are gone.
- `http` 0.49.0.0: a parsed head keeps its fields as slices of packed bytes, and no header map is built. The server parser takes 2.9x fewer CPU cycles, the client parser 2.5x, and the two encoders 2.6x and 2.2x. Breaking: headers are `Pure.Headers`, not `Map<String, List<String>>`. Read them with `header`, `fields`, `has_header`, and `list`, and build them with `empty`, `set`, `add`, and `del`. Encoders write `host` and `connection` first and then the caller's order, not sorted order. The parser entry points `Pure.req.v11`, `Pure.parse.whole`, and `Pure.parse.res.whole` take a `Head`.
- `json` 0.9.0.0: `u32`, `f32`, and `f64` read a number from its bytes and build no `String`. A whole number of at most nine digits reads as an `F64` in 16x fewer CPU cycles, as an `F32` in 3.3x fewer, and as a `U32` in 1.9x fewer. A decimal of at most nine digits reads as an `F64` in 2x fewer. Breaking: `u32.num` takes `Bytes`, and its helpers `u32.dig`, `u32.over`, and `u32.zero` are gone.
- `process` 0.8.0.0: stdin and both outputs cross the effect as packed words, not as a `String`. Twenty 1 MiB round trips through `cat` take 4.2x fewer CPU cycles and a third of the memory. Breaking: `run.raw` and `run.bounded.raw` take a length and `Array<U32>` for stdin and return each output the same way, `read_stdin` returns `U32 & Array<U32>`, and `stdin.read` returns `Bytes`. `run` and `run.bounded` keep their types.
- `gateway` 0.6.0.1: re-pin `bend-kit-camber` to 0.22.0.0, `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `runner` 0.24.0.1: re-pin `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0, `bend-kit-webhooks` to 0.20.0.0 (#1977).
- `jwt` 0.21.0.0: re-pin `bend-kit-crypto` to 0.2.4.0, `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `llm` 0.22.0.0: re-pin `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `oauth2` 0.21.0.0: re-pin `bend-kit-crypto` to 0.2.4.0, `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `sigv4` 0.20.0.0: re-pin `bend-kit-crypto` to 0.2.4.0, `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `webhooks` 0.20.0.0: re-pin `bend-kit-crypto` to 0.2.4.0, `bend-kit-hairpin` to 0.22.0.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `camber` 0.22.0.0: re-pin `bend-kit-http` to 0.48.0.0 (#1977).
- `hairpin` 0.22.0.0: re-pin `bend-kit-http` to 0.48.0.0 (#1977).
- `multipart` 0.5.1.0: re-pin `bend-kit-crypto` to 0.2.4.0 (#1977).
- `postgres` 0.5.1.0: re-pin `bend-kit-crypto` to 0.2.4.0 (#1977).
- `storage` 0.16.0.0: re-pin `bend-kit-crypto` to 0.2.4.0, `bend-kit-http` to 0.48.0.0 (#1977).
- `websocket` 0.6.1.0: re-pin `bend-kit-crypto` to 0.2.4.0 (#1977).
- `http` 0.48.0.0: the server and client stream parsers scan each head once, not twice, and copy fewer header strings. The `serve_req` bench falls from 862 ms to 416 ms. Breaking: `Pure.req.v11` takes the head text and reads only its first line, `Pure.req.v11.lines`, `.pick`, and `.of` are gone, and `Pure.fields_put.dup`, `.tracked`, and `.key` take different arguments.
- `crypto` 0.2.4.0: RSA and ECDSA verification keeps the last parsed public key, so repeated checks with one key do not parse it again.
- `jwt` 0.20.1.0: the canonical base64url check compares in place and does not build a second string. HS256 verification takes 12.3 µs, down from 14.1 µs.
- `storage` 0.15.0.0: a Blob holds eight words per list node. Commit and load of a 4 MiB tree takes 17.2 ms, down from 28.5 ms. Breaking: `Blob.words` is a `Words`, not a `List<&2, U32>`.
- `gateway` 0.6.0.0, `migrate` 0.5.0.0, and `runner` 0.24.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, and every sibling to its current release.
- `jwt` 0.20.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-hairpin` to 0.21.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-json` to 0.8.0.0.
- `llm` 0.21.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-hairpin` to 0.21.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-json` to 0.8.0.0.
- `oauth2` 0.20.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-hairpin` to 0.21.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-json` to 0.8.0.0, `bend-kit-time` to 0.5.0.0, `bend-kit-url` to 0.4.2.0.
- `sigv4` 0.19.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-collections` to 0.3.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-hairpin` to 0.21.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-time` to 0.5.0.0, `bend-kit-url` to 0.4.2.0.
- `webhooks` 0.19.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-hairpin` to 0.21.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-time` to 0.5.0.0.
- `camber` 0.21.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-files` to 0.6.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-json` to 0.8.0.0, `bend-kit-notch` to 0.7.0.0, `bend-kit-resources` to 0.1.0.1, `bend-kit-router` to 0.2.1.0, `bend-kit-time` to 0.5.0.0, `bend-kit-url` to 0.4.2.0.
- `hairpin` 0.21.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-json` to 0.8.0.0, `bend-kit-time` to 0.5.0.0, `bend-kit-url` to 0.4.2.0.
- `storage` 0.14.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-collections` to 0.3.0.0, `bend-kit-files` to 0.6.0.0, `bend-kit-http` to 0.47.0.0, `bend-kit-time` to 0.5.0.0.
- `archive` 0.9.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-hash` to 0.4.0.0, `bend-kit-zlib` to 0.8.0.0.
- `http` 0.47.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-dns` to 0.9.0.0, `bend-kit-encoding` to 0.6.0.0, `bend-kit-http2` to 0.7.0.0, `bend-kit-json` to 0.8.0.0, `bend-kit-resources` to 0.1.0.1, `bend-kit-time` to 0.5.0.0, `bend-kit-url` to 0.4.2.0, `bend-kit-zlib` to 0.8.0.0.
- `postgres` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-dns` to 0.9.0.0.
- `redis` 0.6.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-dns` to 0.9.0.0.
- `stream` 0.6.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-files` to 0.6.0.0, `bend-kit-hash` to 0.4.0.0.
- `text` 0.3.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-tty` to 0.2.1.0, `bend-kit-unicode` to 0.1.1.0.
- `websocket` 0.6.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-time` to 0.5.0.0.
- `cache` 0.4.0.0: re-pin `bend-kit-collections` to 0.3.0.0, `bend-kit-time` to 0.5.0.0.
- `commands` 0.8.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-json` to 0.8.0.0, `bend-kit-sqlite` to 0.1.0.2.
- `crdt` 0.3.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-cbor` to 0.5.0.0.
- `f32array` 0.3.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-files` to 0.6.0.0.
- `journal` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-files` to 0.6.0.0, `bend-kit-hash` to 0.4.0.0.
- `markdown` 0.3.12.0: re-pin `bend-kit-unicode` to 0.1.1.0.
- `notch` 0.7.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-time` to 0.5.0.0.
- `planner` 0.7.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-collections` to 0.3.0.0, `bend-kit-files` to 0.6.0.0, `bend-kit-hash` to 0.4.0.0, `bend-kit-process` to 0.7.0.0.
- `protobuf` 0.3.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-f64` to 0.1.4.3, `bend-kit-time` to 0.5.0.0.
- `regex` 0.12.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-unicode` to 0.1.1.0.
- `scheduler` 0.7.0.0: re-pin `bend-kit-collections` to 0.3.0.0, `bend-kit-time` to 0.5.0.0.
- `template` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-encoding` to 0.6.0.0.
- `tty` 0.2.1.0: re-pin `bend-kit-unicode` to 0.1.1.0.
- `zlib` 0.8.0.0: re-pin `bend-kit-bits` to 0.5.0.0, `bend-kit-bytes` to 0.4.0.0, `bend-kit-hash` to 0.4.0.0.
- `base58` 0.2.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `bits` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `cbor` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `csv` 0.4.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `dns` 0.9.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `encoding` 0.6.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `files` 0.6.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `hash` 0.4.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `http2` 0.7.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `json` 0.8.0.0: re-pin `bend-kit-bytes` to 0.4.0.0, `bend-kit-f64` to 0.1.4.3.
- `multipart` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `process` 0.7.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `property` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `tar` 0.4.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `time` 0.5.0.0: re-pin `bend-kit-bytes` to 0.4.0.0.
- `bytes` 0.4.0.0: re-pin `bend-kit-int` to 0.3.0.0 and build `U64` values from their two `U32` halves. A 64-bit read and write took about 29 µs and now takes less than 0.01 µs. `get.u64be`, `get.u64le`, `set.u64be`, `set.u64le`, and the `Cursor` forms use the new `U64` type.
- `router` 0.2.1.0: re-pin `bend-kit-url` to 0.4.2.0.
- `stats` 0.1.8.3: re-pin `bend-kit-f64` to 0.1.4.3.
- `authz`, `camber`, and `gateway` checks and examples: adopt Camber 0.20.0.0 with matching HTTP, Hairpin, and Time types (#1955).
- `camber` 0.20.0.0, `storage` 0.13.0.0, `jwt` 0.19.0.0, and `llm` 0.20.0.0: re-pin `bend-kit-http` to 0.46.0.0. `jwt` and `llm` also move to `bend-kit-hairpin` 0.20.0.0, and `camber` moves to `bend-kit-time` 0.4.0.0, `bend-kit-int` 0.3.0.0, and `bend-kit-notch` 0.6.0.0. A caller must import those versions (#1955).
- `notch` 0.6.0.0, `scheduler` 0.6.0.0, and `runner` 0.23.0.0: re-pin `bend-kit-time` to 0.4.0.0, whose 64-bit seconds are two `U32` halves, so the timestamp on each log line costs far less (#1955).
- `oauth2` 0.19.0.0 and `sigv4` 0.18.0.0: re-pin `bend-kit-time` to 0.4.0.0, `bend-kit-http` to 0.46.0.0, and `bend-kit-hairpin` to 0.20.0.0. A caller must import those versions (#1955).
- `webhooks` 0.18.0.0: re-pin `bend-kit-http` to 0.46.0.0, `bend-kit-hairpin` to 0.20.0.0, and `bend-kit-time` to 0.4.0.0, whose 64-bit seconds are two `U32` halves. A verify takes about 8.4 µs instead of 1,565 µs. The timestamp window law now covers every time and tolerance. A caller must import those versions (#1954).
- `hairpin` 0.20.0.0: re-pin `bend-kit-http` to 0.46.0.0 and `bend-kit-time` to 0.4.0.0, whose 64-bit seconds are two `U32` halves (#1954).
- `http` 0.46.0.0: re-pin `bend-kit-time` to 0.4.0.0 and `bend-kit-int` to 0.3.0.0, whose 64-bit values are two `U32` halves. `Http.clock.now` and `Http.clock.mono` return the new `Time` types (#1954).
- `time` 0.4.0.0: `Instant` and `Duration` use the two-half `I64` of `int` 0.3.0.0. An RFC 3339 format and parse takes about 1 µs instead of 255 µs. Every law still holds. A caller must import `int` 0.3.0.0 to build or read the seconds (#1953).
- `int` 0.3.0.0: `U64` and `I64` hold two `U32` halves, `W64{hi, lo}`, instead of a list of 64 bits. A multiply and add takes at most 6 ns instead of 64 µs, and a remainder about 0.2 µs instead of 59 µs. Every law still holds. Code that built or matched `Int.U64{Word(64n)}` or called the `Int.Int.*` helpers must change. `I64.from_i32` is new (#1952).
- `markdown` 0.3.11.1, `planner` 0.6.0.1, `redis` 0.5.1.3, `storage` 0.12.2.1, and `template` 0.4.0.3: the README names `fixtures.bend`. In 41 packages the fixed cases that `LAWS.bend` held now live in `fixtures.bend`, and `check.bend` runs them as compiled assertions. `process` has no laws left, so its `LAWS.bend` and `PROOF.bend` are gone.
- `regex` 0.11.0.2 and `stats` 0.1.8.2: the README names `fixtures.bend`, which now holds the fixed cases that `LAWS.bend` held. `check.bend` runs them as compiled assertions. `fmt`, `jwt`, and `llm` move their fixtures the same way with no version change.
- `bech32` 0.1.0.2: prove that XOR cancels over the bits instead of a table of 1024 pairs. `bend PROOF.bend --verdict` takes 2 seconds instead of 141 (#1928).
- `property` 0.4.0.4: re-pin `bend-kit-random` to 0.2.0.0, whose `random.bend` holds no OS entropy, so `bend PROOF.bend --verdict` reaches no foreign effects (#1916).
- `planner` 0.6.0.0: move the planning and scheduling models to `pure.bend` so proofs import no foreign effects. `bend PROOF.bend --verdict` can now reach the kernel check (#1916).
- `archive` 0.8.0.0: move ZIP reading to `read.bend` so proofs import no foreign effects; `bend PROOF.bend --verdict` now checks the pure imports (#1916).
- `notch` 0.5.0.0: move stamped output to `io.bend` so proofs import no foreign effects; `bend PROOF.bend --verdict` now reaches BendTT (#1916).
- `files` 0.5.0.0: move path helpers to `pure.bend` so `bend PROOF.bend --verdict` can check path proofs without foreign effects (#1916).
- `process` 0.6.0.0: move result conversion and error checks to `pure.bend` so proofs import no foreign effects; `bend PROOF.bend --verdict` now reaches the pure laws (#1916).
- `random` 0.2.0.0: move `entropy` and `from_os` to `os.bend` so proofs import no foreign effects; `bend PROOF.bend --verdict` can check the pure generator (#1916).
- `tty` 0.2.0.0: move terminal effects to `os.bend` so proofs import no foreign effects; `bend PROOF.bend --verdict` now reaches the BendTT kernel (#1916).
- Bitcoin protocol development moved to [Sigmoid](https://github.com/paymog/sigmoid-wallet). Existing hub imports still work. See the [migration note](bitcoin).
- `f64` 0.1.4.3: separate decimal reader cutoff, exponent selection, and quotient steps for proof checking; parsing behavior is unchanged (#1415).
- `f64` 0.1.4.2: separate alignment from rounding in the exact negative-exponent decimal reader; parsing behavior is unchanged (#1415).
- `f64` 0.1.4.1: keep the shortest decimal for a power of two inside its rounding interval, so reading it back no longer returns the preceding double (#1415).
- `redis` 0.5.1.2: stop rendering a RESP integer once all of its digits have been written (#1424).
- `redis` 0.5.1.1: prove RESP reply-type classification for every byte and that decoding a proper prefix of a valid reply returns `More` (#1424).
- `csv` 0.3.0.5: prove that parsing an encoded document returns the original records for canonical byte fields and representable document lengths. This includes distinguishing a record with no fields from a record with one empty field (#1426).
- `postgres` 0.4.2.1: prove that backend body decoding accepts and rejects the same frame regardless of bytes outside it.
- `text` 0.2.2.6: reject unequal matches in the hash-collision fallback and prove that applying a unified line diff produces the target text (#1444).
- `files` 0.4.0.4: keep exactly one leading slash in the parent of an absolute path (#1830).
- `hairpin` 0.19.1.2: use HTTP 0.45.1.6's case-insensitive credential stripping on cross-origin redirects (#1437, #1527).
- `parse` 0.2.0.1: use JSON 0.7.3.3 for the parser example's byte encoding (#1416).
- `bignum` 0.1.0.1: prove that signed multiplication agrees with exact integer arithmetic for all canonical operands (#1423).
- `webhooks` 0.17.1.2: reject timestamps outside the freshness window even when their signed difference overflows. Signing now rejects timestamps with more than 18 digits, as verification does (#1422).
- `multipart` 0.4.0.0: move `form` and `boundary.new` to `form.bend` so callers can use the pure codec without loading crypto. Apply the same header size limit whether a header arrives whole or split (#1428).
- `router` 0.2.0.1: prove pairwise route matching, exact parameter capture, and rejection of duplicate or invalid parameter names (#1439).
- `dns` 0.8.2.0: add A/IN query decoding and a single-answer response builder. Prove query admission and round trips over valid host names and 16-bit transaction IDs (#1427).
- `csv` 0.3.0.4: keep parser step counts from wrapping at the largest byte lengths and prove that parser failures and cursor offsets stay within the input bounds (#1426).
- `bitcoin` 0.1.5.0, `multipart` 0.4.1.0: re-pin `bend-kit-crypto` to 0.2.3.0 (#1694).
- `jwt` 0.18.1.0, `oauth2` 0.18.1.0, `postgres` 0.4.2.0, `sigv4` 0.17.2.0, `storage` 0.12.2.0, `webhooks` 0.17.2.0, `websocket` 0.5.1.0: re-pin `bend-kit-crypto` to 0.2.3.0, and `storage` to `bend-kit-files` 0.4.0.4 (#1694).
- `bitcoin` 0.1.6.0: add BIP32 paths and extended keys in `bip32.bend`: path text, the 78-octet encoding, xprv/xpub text through `ext.encode` and `ext.decode`, the master key from a seed, and child key derivation (`ckd`, `neuter`, `derive`) through `secp256k1`. Proves that paths read back from their text and extended keys from their octets (#1622).
- `bitcoin` 0.1.7.0: add the BIP341 Taproot tweak (`taproot.tweak`, `taproot.output_key`, `taproot.seckey`), `p2wpkh.script` and `p2tr.script`, and the PSBT finalizer and extractor (`Psbt.finalize`, `Psbt.extract`) for P2WPKH and Taproot key path inputs (#1721, #1798).
- `unicode` 0.1.1.0: add `nfkd`, compatibility decomposition, checked against every `NormalizationTest.txt` line (#1724).
- `bitcoin` 0.1.8.0: `mnemonic.seed` applies NFKD to the mnemonic and passphrase through `unicode`, so non-ASCII text works; the BIP39 Japanese vectors pass. Re-pin `bend-kit-secp256k1` to 0.1.0.1 (#1724).
- `bitcoin` 0.1.7.1: prove that `finalize` then `extract` gives each signer's witness, and that `finalize` keeps the global and output maps (#1802).
- `secp256k1` 0.1.0.1: run every Wycheproof `ecdsa_secp256k1_sha256_bitcoin_test.json` case in `check.bend` on both lanes (#1710).
- `url` 0.4.2.0: add `show` for absolute URLs. Prove that octet paths and valid absolute URLs round-trip, and that resolving nonempty local paths removes dot segments without changing how absolute references are handled (#1420).
- `collections` 0.3.0.0: prove that `Vec.get` after `Vec.set` agrees with the list model for both in-bounds and out-of-bounds indices. Removes the old Vec proof fixtures; runtime APIs are unchanged (#1441).
- `collections` 0.2.0.0: prove ordered-map balance and exact size changes, deque pop behavior against the list view, and heapsort sortedness and permutation. Removes redundant proof fixtures and changes the balance law signatures; runtime APIs are unchanged (#1441).
- `commands` 0.7.0.0: prove histories have the same persisted state, records, and outbox as their first deliveries, and prove the SQLite writer's operation order. The low-level payload comparator `same` moves to `model.bend`; `handle` and the database schema are unchanged (#1451).
- `crdt` 0.2.3.6: prove exact counter updates, including overflow and unchanged replicas, and that bounded values agree with exact totals whenever they fit (#1454).
- `bitcoin` 0.1.4.0: add BIP39 mnemonics: the English wordlist in `bip39.bend`, `mnemonic`, `mnemonic.check`, and `mnemonic.seed`. Proves that word indices map back to their words, and that entropy and checksum bits round-trip through word indices with a canonical decode. Non-ASCII mnemonics and passphrases fail, because NFKD is not done (#1621).
- `crypto` 0.2.3.0: add `ripemd160.words` and `hash160.words` (RIPEMD-160 of SHA-256) for Bitcoin addresses and BIP32 fingerprints (#1613).
- `resources` 0.1.0.1: prove that reserved units equal the sum of outstanding grants through any trace from an empty pool that uses only issued grants (#1447).
- `bitcoin` 0.1.3.0: add scripts and addresses in `address.bend`: P2PKH, P2WPKH, and P2TR scriptPubKeys, SegWit addresses (BIP173 and BIP350), Base58Check P2PKH, and WIF keys. Proves that `convertbits` round-trips and is canonical, and that SegWit and P2PKH addresses decode back exactly on networks with the same parameters (#1620).
- `secp256k1` 0.1.0.0: new package. ECDSA with low S, BIP340 Schnorr signatures, DER conversion, and BIP32/BIP341 key tweaks through libsecp256k1 (#1614).
- `bitcoin` 0.1.2.0: add PSBT v0 (BIP174 with the BIP371 Taproot fields) in `psbt.bend`: parse and serialize over octets and base64, typed getters for the signing fields, and `put` to add signatures. Proves that parse inverts serialize for every valid PSBT with unknown keys kept, that parse accepts only the octets serialize makes, and that a parsed PSBT has no duplicate keys and an unsigned transaction without scripts or witnesses (#1619).
- `scheduler` 0.5.0.0: prove selection liveness, ticket conservation over queue transitions, and the first future fixed-rate tick. Breaking for proof consumers: removes redundant queue counter and recurrence formula laws. Runtime APIs are unchanged (#1455).
- `bech32` 0.1.0.1, `base58` 0.1.0.1: publish `LAWS.bend` and `PROOF.bend` through `publish.bend`, so other packages can use the round-trip and canonical laws in their proofs. The proofs now import `lemmas` from the hub.
- `bitcoin` 0.1.1.0: add BIP143 and BIP341 key path sighashes (`sighash.bip143`, `sighash.bip341`, and the pure messages in `sighash.bend`). Proves that ANYONECANPAY, NONE, and SINGLE leave out the inputs and outputs they exclude, and that equal messages sign the same input amount and script (#1618).
- `bitcoin` 0.1.0.0: new package. Serializes and parses legacy and SegWit (BIP144) transactions and computes txid and wtxid. Proves that parse inverts serialize for every valid transaction and that parse accepts only the octets serialize makes (#1617).
- `bech32` 0.1.0.0: new package. Bech32 and Bech32m encode and decode (BIP173, BIP350). Proves that decode inverts encode for every valid input and that decode accepts only the strings encode makes (#1616).
- `base58` 0.1.0.0: new package. Base58 with the Bitcoin alphabet over `Bytes` and octet strings. Proves that decode inverts encode for every octet string and that decode accepts only canonical text (#1615).
- `regex` 0.11.0.0: prove compiled capture slots are in bounds for representable patterns. The low-level lexer helpers now return one lexeme; `lex.step`, `compile`, and the matching APIs keep their signatures (#1409).
- `regex` 0.10.0.2: build bit-matcher rows from the Pike closure and prove their start/end context agrees with the actual text position for patterns without word boundaries (#1409).
- `regex` 0.10.0.1: prove that the canonical DFA trace and the unskipped Pike VM agree without assumptions about assertion tags. Match behavior is unchanged (#1409).
- `regex` 0.10.0.0: compute the first-character sets against the same instructions used for matching. The low-level `first`, `first.seen`, and `lead.of` helpers now take the instruction trie.
- `regex` 0.9.0.4: reject unsupported POSIX classes instead of treating them as ordinary class members. Prove that compile accepts exactly the token streams with balanced groups and legal quantifiers (#1409).
- `http2` 0.6.0.4: the frame encoder writes its nine header bytes in `encode.header`, then copies the payload. The bytes are unchanged.
- `http2` 0.6.0.3: prove that splitting a canonical, representable frame buffer cannot change a completed frame or error, and that a successful parse keeps new bytes only in the unread remainder. Runtime code is unchanged. The published README states that law (#1413).
- `http` 0.45.1.6: prove that read boundaries do not change HTTP/1.1 response framing or the first request and its unread bytes. The response preallocation limit is unchanged (#1411).
- `http` 0.45.1.5: prove that, after the request head, chunked request framing is independent of the read split, including the body cap, malformed or incomplete chunks, and the unread remainder (#1411).
- `http` 0.45.1.4: search for the end of the head in place on HTTP/1.1 requests and responses, without copying the search window. Prove that resuming after an incomplete head finds the same delimiter as searching from the start (#1411).
- `http` 0.45.1.3: prove that cross-origin redirects strip caller credentials, including mixed-case names, and that representable request bodies round-trip. `serve.frame` includes unread pieces in the remainder after the first request (#1411).
- `runner` 0.22.0.16: adopt Journal 0.4.0.3 without changing the journal format (#1524).
- `runner`: prove crash replay of op-only journal bytes equals applying their complete operation prefix, including torn headers and payloads (#1448).
- `runner` 0.22.0.15: prove that the fixed-width journal operations round-trip when their numeric fields fit the format. Journal bytes and codec signatures are unchanged (#1448).
- `journal` 0.4.0.3: prove that shipped replay matches the list model and recovers exactly the committed records at every byte cut of a written log. Runtime code and wire format are unchanged (#1457).
- `zlib` 0.7.0.10: prove that gzip and zlib round-trip canonical buffers under 64 MiB and reject incorrect checksums or gzip size fields. Prove rejection of reserved first block types and truncated gzip trailers on members with no header flags. Gzip skips copying the first member's output into an empty buffer (#1431).
- `zlib` 0.7.0.9: `deflate` gives its block loop `n + 1` rounds of fuel instead of `n / 32768 + 1` (each block takes at least one byte, so the loop still ends at the last block). Output is unchanged on the bench (1,083,353 bytes; inflate 111.3 ms, deflate 265.4 ms, within run-to-run noise). New law `deflate_roundtrip`: `inflate(deflate(b)) == Some{b}` for every canonical buffer under 2^26 bytes, proved in `rt-proof.bend` and `roundtrip-proof.bend` (#1431).
- `zlib` 0.7.0.8: fixed blocks go out through `Encode.emit` with fixed code arrays (same bits). The dynamic-block check also refuses a run symbol above 18, extra bits wider than 32, and more runs than inflate's header loop reads; the match finder takes only a chain candidate before the current position. None of these changes the output on the bench (1,083,353 bytes; inflate 107.6 ms, deflate 256.6 ms). New proof files show that a fixed or checked dynamic block, and a stream of them, decodes to its tokens' bytes (#1431).
- `zlib` 0.7.0.7: a packed match copy whose output is not word-aligned takes the byte loop (the alignment prefix makes this happen only when fewer than four bytes remain), and the whole-word count is `len - (len & 3)`. Output and speed are unchanged. `copy-proof.bend` proves that both match-copy paths append the `len` bytes that start `d` back (#1431).
- `zlib` 0.7.0.6: before a dynamic block goes out, `deflate` builds its Huffman tables with the decoder's own `Bits.Huff.from_lens` and checks that every code it writes decodes to its symbol; a block that fails goes out with fixed codes. The round-trip proof (#1431) rests on this check instead of a proof of `from_lens`. Output is unchanged on the bench; deflate is about 1% slower and inflate about 5% faster. `inflate` grows its output buffer by wrapping the old tree in zero subtrees instead of copying it. Adds the bit, writer, reader, Huffman-table, and output-buffer proof files for the round trip.
- `markdown` 0.3.11.0: prove for every input that safe mode, with or without `gfm`, writes only the renderer's own tags, escapes all text and attribute values, and writes no `href` or `src` with a scheme that cmark's safe mode refuses. Inline nodes carry their parts instead of finished HTML, so only the renderer writes tags; the safe-mode URL check runs on the encoded URL; a table keeps its delimiter cells until it renders. Output and render time are unchanged. Drop the two `esc` helper laws and the five safe-mode fixtures the new law covers.
- `jwt` 0.18.0.1: prove `unb64u(b64u(b)) == Some{b}` for every canonical buffer whose base64 length fits a U32, and that `b64u` writes only the RFC 4648 §5 alphabet; drop the four base64url fixtures they cover. The README lists the five laws. Code is unchanged.
- `cbor` 0.4.0.0: prove `decode(encode(v)) == Some{v}` for every value `encode` accepts with canonical string payloads and a U32-sized encoding, and drop the fixtures it covers. The writer grows by copying its words into a buffer twice the size instead of nesting the old one, and the decoder copies string payloads with `Bytes.slice`; the `w.room` signature changes and `w.span.go` is gone. Bench times match 0.3.0.4. Moves the `bytes` slice lemmas from `buffer-proof.bend` to `slice-proof.bend` (proof files only).
- `bytes` 0.3.3.5: prove `from_base64(to_base64(b)) == Some{b}` for every canonical buffer up to 3221225469 bytes. The README lists the laws proved since 0.3.3.4 and the U32 length limit of each. Code is unchanged.
- `json` 0.7.3.3: build every parsed string and number through the doubling writer, and split the UTF-8 and string-byte dispatch into small steps, so the packed parser can be proved against the octet model. Behavior is unchanged; parsing is about 18% slower on the string-heavy benchmark. Prove the writer, run, number, and string steps of the packed parser; the full byte round trip is still open (#1417).
- `jwt` 0.18.0.0: prove that `inspect` passes only tokens whose header names the pinned alg, that it passes exactly the tokens meeting the RFC 7519 claim spec, and that `unb64u` accepts only canonical base64url text. `unb64u` copies its decoded buffer with `Bytes.clone` instead of a slice. The `b64u.go` and `unb64u.go` helpers drop their accumulator arguments, and `b64u.push`, `unb64u.pad`, `unb64u.same`, `unb64u.canon`, and `head.alg` leave `jwt.bend`.
- `oauth2` 0.18.0.0: reject callbacks with no query state, and ignore fragments before looking for query parameters.
- `cbor` 0.3.0.4: prove that `encode` rejects exactly the values that violate the UTF-8, simple-code, or half-float restrictions, even when nested.
- `process` 0.5.2.5: make JS `run` and `run.bounded` non-blocking across Bend fibers by driving the three-pipe pump, leader wait, and `WNOHANG` reap cooperatively via `io_park_on` over the shared `process_posix_spawn` helper (preserving child FD isolation on `run` and `run.bounded`).
- `sqlite` 0.1.0.2: bound native C handle-table memory (`sqlite/effs/sqlite.c`) with an open-addressing hash map and backward-shift deletion (`O(live_handles)` memory, floor 64, strictly monotonic non-reused `u32` IDs).
- `llm` proofs: prove different-buffer line refinement, arbitrary valid scan cursors, pending-CR normalization, event-drain refinement, fuel sufficiency, scanner-prefix extension, and future-feed frontier comparisons. Preserve canonical event histories and remaining-input reserves through drains. Universal nonempty chunk fusion remains unproved and is not declared as a law.
- `http` checks: keep the HTTP error kind, errno, and message in retry fixture failures. Add a focused repeated retry fixture for native and Bun diagnosis.
- `llm` 0.19.2.0: add DeepSeek token-header auth, `max_tokens`, and non-reasoning streaming with OpenAI reply and event codecs.
- `runner` 0.22.0.13: adopt Time 0.3.0.6, HTTP 0.45.1.2, Hairpin 0.19.1.1, and Webhooks 0.17.1.1.
- `authz`, `camber`, and `gateway` checks and examples: adopt Camber 0.19.2.3 and remove the completed dependency-wave allowances.
- `camber` 0.19.2.3: align the README release, HTTP, and Notch guidance with its imports.
- `jwt` 0.17.1.1: adopt HTTP 0.45.1.2 and Hairpin 0.19.1.1.
- `llm` 0.19.1.1: adopt HTTP 0.45.1.2 and Hairpin 0.19.1.1.
- `oauth2` 0.17.1.1: adopt Time 0.3.0.6, HTTP 0.45.1.2, and Hairpin 0.19.1.1.
- `sigv4` 0.17.1.1: adopt Time 0.3.0.6, HTTP 0.45.1.2, and Hairpin 0.19.1.1.
- `webhooks` 0.17.1.1: adopt Time 0.3.0.6, HTTP 0.45.1.2, and Hairpin 0.19.1.1.
- `authz` checks and Camber examples: adopt Camber 0.19.2.2 with matching HTTP and Time types.
- `camber` 0.19.2.2: adopt Time 0.3.0.6, HTTP 0.45.1.2, and Notch 0.4.0.6.
- `hairpin` 0.19.1.1: adopt Time 0.3.0.6 and HTTP 0.45.1.2 with matching clock types.
- `storage` 0.12.1.1: adopt HTTP 0.45.1.2 for synchronization.
- `http` 0.45.1.2: adopt Time 0.3.0.6 with bounded native timezone lookup.
- `websocket` deadline checks: adopt Time 0.3.0.6.
- `notch` 0.4.0.6: adopt Time 0.3.0.6 with bounded native timezone lookup.
- `cache`, `protobuf`, `scheduler`, and `wire` checks and benchmarks: adopt Time 0.3.0.6.
- `site`: remove unused generated exports from the playground bundle. Cut JavaScript from 2,571,142 to 801,870 bytes without changing Markdown output.
- `site`: add getting-started, changelog, and roadmap routes, with header links and static output.
- `site`: keep package README links on the site, add heading anchors, and resolve other source links without a document-wide base URL.
- `authz`, `camber`, and `gateway` checks and examples: adopt Camber 0.19.2.1 and remove the final Camber pin allowance.
- `camber` 0.19.2.1: publish the README with the current self-import pins.
- `authz`, `camber`, and `gateway` checks and examples: adopt Camber 0.19.2.0 with the HTML response helper. Remove the completed Camber pin allowance.
- `camber` 0.19.2.0: add `html(status, body)` for packed UTF-8 responses with `text/html; charset=utf-8`.
- `planner` 0.5.1.3: adopt Process 0.5.2.4 with child file descriptor isolation.
- `http` 0.45.1.1: align the fetch and server README examples with the Wire 0.4.9.0 release.
- `runner` 0.22.0.12: adopt Webhooks 0.17.1.0, Hairpin 0.19.1.0, HTTP 0.45.1.0, and Wire 0.4.9.0 in the outbox example. Remove the completed dependency-wave allowances.
- `jwt` 0.17.1.0: adopt HTTP 0.45.1.0 and Hairpin 0.19.1.0.
- `llm` 0.19.1.0: adopt HTTP 0.45.1.0 and Hairpin 0.19.1.0; align Wire in runtime checks.
- `oauth2` 0.17.1.0: adopt HTTP 0.45.1.0 and Hairpin 0.19.1.0; align Wire in runtime checks.
- `sigv4` 0.17.1.0: adopt HTTP 0.45.1.0 and Hairpin 0.19.1.0.
- `webhooks` 0.17.1.0: adopt HTTP 0.45.1.0 and Hairpin 0.19.1.0; align Wire in runtime checks.
- `authz`, `camber`, and `gateway` checks and examples: adopt Camber 0.19.1.0 with matching HTTP and Hairpin types.
- `camber` 0.19.1.0: adopt HTTP 0.45.1.0 and Wire 0.4.9.0.
- `hairpin` 0.19.1.0: adopt HTTP 0.45.1.0 and Wire 0.4.9.0.
- `storage` 0.12.1.0: adopt HTTP 0.45.1.0 and Wire 0.4.9.0 for synchronization.
- `http` 0.45.1.0: adopt Wire 0.4.9.0 and DNS 0.8.1.0 with matching socket types.
- `postgres` 0.4.1.0: adopt Wire 0.4.9.0 and DNS 0.8.1.0.
- `redis` 0.5.1.0: adopt Wire 0.4.9.0 and DNS 0.8.1.0.
- `dns` 0.8.1.0: adopt Wire 0.4.9.0.
- `stream` 0.5.1.0: adopt Wire 0.4.9.0 in transfers and live checks.
- `http` checks: start both private-CA listeners without reverse DNS. Check assigned loopback addresses and readiness when host lookup fails.
- `runner` 0.22.0.11: reject malformed retry-map order, duplicate keys, cached sizes, weight bounds, and registry mismatches in snapshots. Prove live-ticket lookup coverage and failure-count updates. Preserve original retry starts across retries and deferrals.
- `runner` 0.22.0.10: reject snapshot heaps with invalid cached sizes or scheduler order at any depth. Prove that accepted heaps meet the scheduler order and exact-size invariants. Preserve valid heap shape and contents with one linear validation pass.
- `http` checks: report the late-observer listener's assigned port with `READY <port>`. Use that port for the socket check and pass only the output prefix to the process finisher.
- `websocket` checks: use OS-assigned loopback ports for full and partial-frame EOF sessions. Check native and JavaScript acceptance with both former ports held open.
- `storage` checks: retain stream failure details and identify fixture ports. Require the expected truncation and digest errors. Add a focused 20-round HTTP resource diagnostic; the intermittent connection failure remains unresolved.
- `template` CI: run all 142 Mustache, Unicode, and nested-partial cases in the package job with pinned Bend. Check harness failure handling and use the current Encoding pin.
- `http` checks: start mTLS fixtures without reverse DNS. Report each compiler and runtime phase and preserve server diagnostics on failure. Inject failures in both lanes without printing fixture private keys.
- `runner` 0.22.0.9: reject overlapping live and dead snapshot ids and mismatched dead lookup keys. Prove that accepted registry identities meet the first Revive's uniqueness assumptions.
- `runner` 0.22.0.14: refuse ticket counter exhaustion before the runtime Nat ceiling. Prove the admitted enqueue bound and check refusal, replay, and compaction in native and Bun runs.
- `runner` 0.22.0.8: reject snapshots whose next id is not above every pending, running, and dead ticket id or dead lookup key. Prove accepted freshness and its preservation through orphan recovery.
- `runner` 0.22.0.7: reject duplicate snapshot ticket ids within pending, within running, and across both registries. Prove that accepted snapshots and orphan requeues establish the accounting proof's queue-id conditions.
- `http` checks: clear the serving log before each background launch so the JS lane cannot read the native lane's READY line. Repeat the delayed JS serving failure and keep exact PID counts and leak checks.
- `wire` checks: attempt both firewall rule removals and retry failed deletions once. Preserve setup and client failures. SIGINT and SIGTERM stop and reap the isolated client before cleanup. Required Linux tests compare firewall state after recoverable failures and interruption.
- `http` checks: pass native thread and GPU options between `+RTS` and `-RTS`. Keep fixture modes and ports as application arguments in the drain, admission, limits, and outcome harnesses.
- `time` 0.3.0.6: bound native timezone lookup continuations on Bend 2.0.40. Check New York DST transitions and POSIX footer offsets, DST flags, abbreviations, and local times in both runtime lanes.
- `websocket` CI: compile and run the existing acceptance checks on Linux and macOS arm64, including sibling Wire and libcrypto effects.
- CI: retry pinned Bend downloads up to three times with fresh release redirects and bounded timeouts. Log safe response headers on failure and keep checksum verification before installation.
- `storage` CI: require the raw pure proof checker to pass. Keep the scoped verdict policy for runtime code and other packages.
- `websocket` 0.5.0.0: add `ms: U32` write deadline (`0` = none, `1..2147483647` = deadline in ms) to `send`, `close`, and `io.send`, and thread `ms` through `handshake` and `recv` internal control-frame writes (Ping→Pong, Close echo, protocol-fault Close) over both `ws://` (`Wire.send.words.deadline`) and `wss://` (`Wire.tls.send.words.deadline`). Callers must call `shutdown` after a write timeout/error.
- `process` 0.5.2.4: spawn JS children via `posix_spawnp` to eliminate Bun `pidfd` descriptor leaks and close inherited parent file descriptors `>= 3` on both native and JS targets (`addclosefrom_np(3)` on Linux, `POSIX_SPAWN_CLOEXEC_DEFAULT` on macOS).
- `wire` 0.4.9.0: add `tls.send.words.deadline` with a single monotonic write budget across OpenSSL `WANT_READ`/`WANT_WRITE` retries in both C and JS, capping each `SSL_write` to one 16 KiB TLS plaintext record for accurate partial-progress accounting and bounded stall/trickle termination.
- `llm` proofs: prove event-boundary drain pauses preserve complete parser state and messages for arbitrary fixed chunk cuts and finite drain budgets. Arbitrary chunk re-partitioning remains unproved.
- `sigv4` 0.17.0.4: reject overflowing, empty, and invalid XML numeric character references.
- `runner` 0.22.0.6: use current Webhooks, Hairpin, and HTTP releases in the outbox example.
- `jwt` 0.17.0.3: use current HTTP and Hairpin releases with matching types.
- `llm` 0.19.0.3: use current HTTP and Hairpin releases with matching types.
- `oauth2` 0.17.0.3: use current HTTP and Hairpin releases with matching types.
- `sigv4` 0.17.0.3: use current HTTP and Hairpin releases with matching types.
- `webhooks` 0.17.0.3: use current HTTP and Hairpin releases with matching types.
- `camber` 0.19.0.3: adopt HTTP 0.45.0.3 with Zlib 0.7.0.5.
- `hairpin` 0.19.0.3: adopt HTTP 0.45.0.3 with Zlib 0.7.0.5.
- `storage` 0.12.0.3: adopt HTTP 0.45.0.3 with Zlib 0.7.0.5.
- `archive` 0.7.0.4: adopt Zlib 0.7.0.5.
- `http` 0.45.0.3: adopt Zlib 0.7.0.5 for pure and native decompression.
- `storage` checks: add deterministic native and Bun writer kills at every sync and rename boundary, plus disposable APFS forced-detach trials. Record the procedure, results, and physical qualification limits in [storage/recovery.md](storage/recovery.md).
- `camber` probes: replace pre-work readiness sleeps with an explicit synchronous stdout flush in both lanes. Preserve workload clocks and yielding controls. JSON observation runners accept fresh receipt paths.
- `f32array` 0.2.5.0: add IO byte conversions that reuse native packed buffers. File reads use them. On Bend 2.0.40, 16 MiB little-endian decoding and encoding fall from 2.109958 / 1.143792 ms to 0.074750 / 0.037208 ms in 21 interleaved runs. Pure converters and their laws remain unchanged.
- `zlib` 0.7.0.5: copy non-overlapping inflate matches by packed words, with a cached carry for unaligned sources. Keep byte copies for overlaps. The 4 MiB benchmark falls from 114.988250 ms to 110.409250 ms on Bend 2.0.40 in 21 interleaved runs.
- `text` 0.2.2.5: split String lines with a direct LF pattern. The 10,000-line diff median falls from 5.859333 ms to 5.610250 ms on Bend 2.0.40. Line joining and diff reconstruction remain proved.
- `llm` proofs: prove bounded observational composition of the actual SSE feed across arbitrary adjacent chunks and valid readers, including compaction, pending CR, and persistent IDs. Complete different-buffer field refinement and dispatch content also check. Interleaved-drain invariance is not claimed.
- `bytes` 0.3.3.4: expose a canonical packed-buffer check for callers that build `Bytes` directly, and prove the bounded string round trip and in-range read-after-write behavior.
- `bytes` proof: prove canonical append preserves arbitrary bounded octet strings, including aligned and unaligned destinations, growth, empty inputs, and exact-capacity buffers.
- `stats` 0.1.8.1: prove Newton convergence and remove integer square root certification and its search fallback.
- `runner` 0.22.0.5: use current sibling releases with matching types.
- `jwt` 0.17.0.2: use current sibling releases with matching types.
- `llm` 0.19.0.2: use current sibling releases with matching types.
- `oauth2` 0.17.0.2: use current sibling releases with matching types.
- `sigv4` 0.17.0.2: use current sibling releases with matching types.
- `webhooks` 0.17.0.2: use current sibling releases with matching types.
- `camber` 0.19.0.2: use current sibling releases with matching types.
- `hairpin` 0.19.0.2: use current sibling releases with matching types.
- `storage` 0.12.0.2: use current sibling releases with matching types.
- `archive` 0.7.0.3: use current Bytes, Hash, and Zlib releases with matching types.
- `http` 0.45.0.2: use current sibling releases with matching types.
- `postgres` 0.4.0.2: use current Bytes and DNS releases with matching types.
- `redis` 0.5.0.2: use current Bytes and DNS releases with matching types.
- `stream` 0.5.0.3: use current Files and Bytes releases with matching types.
- `commands` 0.6.0.3: use current sibling releases with matching types.
- `crdt` 0.2.3.5: use current sibling releases with matching types.
- `f32array` 0.2.4.3: use current sibling releases with matching types.
- `journal` 0.4.0.2: use current sibling releases with matching types.
- `migrate` 0.4.1.3: prove the strict JSON wire round trip for valid, wire-representable records. Uses `bend-kit-json@0.7.3.3` (#1459).
- `migrate` 0.4.1.2: use current sibling releases with matching types.
- `notch` 0.4.0.5: use current sibling releases with matching types.
- `planner` 0.5.1.2: use current sibling releases with matching types.
- `protobuf` 0.2.2.2: use current sibling releases with matching types.
- `regex` 0.9.0.3: use current sibling releases with matching types.
- `template` 0.4.0.2: use current sibling releases with matching types.
- `text` 0.2.2.4: use current sibling releases with matching types.
- `zlib` 0.7.0.4: use current sibling releases with matching types.
- `bits` 0.4.0.2: use current sibling releases with matching types.
- `cbor` 0.3.0.3: use current sibling releases with matching types.
- `csv` 0.3.0.3: use current sibling releases with matching types.
- `dns` 0.8.0.2: use current sibling releases with matching types.
- `encoding` 0.5.0.3: use current sibling releases with matching types.
- `files` 0.4.0.3: use current sibling releases with matching types.
- `hash` 0.3.2.4: use current sibling releases with matching types.
- `http2` 0.6.0.2: use current sibling releases with matching types.
- `json` 0.7.3.2: use current sibling releases with matching types.
- `multipart` 0.3.0.4: use current sibling releases with matching types.
- `process` 0.5.2.3: use current sibling releases with matching types.
- `property` 0.4.0.3: use current sibling releases with matching types.
- `tar` 0.3.0.4: prove that every file payload returned by the decoder is an exact in-bounds slice of the source archive (#1403).
- `tar` 0.3.0.3: use current sibling releases with matching types.
- `time` 0.3.0.5: use current sibling releases with matching types.
- `websocket` 0.4.1.7: use current sibling releases with matching types.
- `bytes` 0.3.3.3: align the cursor import example with the package release.
- `jwt` 0.17.0.1: use current sibling releases with matching types.
- `llm` 0.19.0.1: use current sibling releases with matching types.
- `oauth2` 0.17.0.1: use current sibling releases with matching types.
- `sigv4` 0.17.0.1: use current sibling releases with matching types.
- `webhooks` 0.17.0.1: use current sibling releases with matching types.
- `camber` 0.19.0.1: use current sibling releases with matching types.
- `hairpin` 0.19.0.1: use current sibling releases with matching types.
- `storage` 0.12.0.1: use current sibling releases with matching types.
- `archive` 0.7.0.2: use current sibling releases with matching types.
- `http` 0.45.0.1: use current sibling releases with matching types.
- `postgres` 0.4.0.1: use current sibling releases with matching types.
- `redis` 0.5.0.1: use current sibling releases with matching types.
- `stream` 0.5.0.2: use current sibling releases with matching types.
- `zlib` 0.7.0.3: use current sibling releases with matching types.
- `commands` 0.6.0.2: use current sibling releases with matching types.
- `crdt` 0.2.3.4: use current sibling releases with matching types.
- `f32array` 0.2.4.2: use current sibling releases with matching types.
- `journal` 0.4.0.1: use current sibling releases with matching types.
- `migrate` 0.4.1.1: use current sibling releases with matching types.
- `notch` 0.4.0.4: use current sibling releases with matching types.
- `planner` 0.5.1.1: use current sibling releases with matching types.
- `protobuf` 0.2.2.1: use current sibling releases with matching types.
- `regex` 0.9.0.2: use current sibling releases with matching types.
- `template` 0.4.0.1: use current sibling releases with matching types.
- `text` 0.2.2.3: use current sibling releases with matching types.
- `bits` 0.4.0.1: use current sibling releases with matching types.
- `cbor` 0.3.0.2: use current sibling releases with matching types.
- `csv` 0.3.0.2: use current sibling releases with matching types.
- `dns` 0.8.0.1: use current sibling releases with matching types.
- `encoding` 0.5.0.2: use current sibling releases with matching types.
- `files` 0.4.0.2: use current sibling releases with matching types.
- `hash` 0.3.2.3: use current sibling releases with matching types.
- `http2` 0.6.0.1: use current sibling releases with matching types.
- `json` 0.7.3.1: use current sibling releases with matching types.
- `multipart` 0.3.0.3: use current sibling releases with matching types.
- `process` 0.5.2.2: use current sibling releases with matching types.
- `property` 0.4.0.2: use current sibling releases with matching types.
- `tar` 0.3.0.2: use current sibling releases with matching types.
- `time` 0.3.0.4: use current sibling releases with matching types.
- `websocket` 0.4.1.6: use current sibling releases with matching types.
- `bytes` 0.3.3.2: import Int by name without changing its version or public types.
- `tty` 0.1.0.2: import Unicode by name without changing its version or text behavior.
- `tty` 0.1.0.3: reach the requested width even when the final grapheme absorbs the first padding space (#1834).
- `template` 0.4.0.0: mark nonempty source lines in parsed nodes. Both renderers indent nested standalone partials once, preserve blank lines and variable newlines, and keep the 64-level limit. Add `NLine` and remove the old output indentation and trimming helpers.
- `f32array` 0.2.4.1: prove the big-endian array-to-Bytes-to-array round trip for every input below `2^30` elements. Share the little-endian proof stack and retain all F32 bit patterns in the law's domain.
- `runner` 0.22.0.4: align the webhook example and its published guidance with Hairpin 0.19.0.0 and Webhooks 0.17.0.0. Remove the completed Hairpin consumer pin exceptions.
- `jwt` 0.17.0.0: use Hairpin 0.19.0.0 with matching HTTP models.
- `llm` 0.19.0.0: use Hairpin 0.19.0.0 with matching HTTP models and pure verdicts.
- `oauth2` 0.17.0.0: use Hairpin 0.19.0.0 with matching HTTP models.
- `sigv4` 0.17.0.0: use Hairpin 0.19.0.0 with matching HTTP models.
- `webhooks` 0.17.0.0: use Hairpin 0.19.0.0 with matching HTTP models and pure verdicts.
- `hairpin` 0.19.0.0: isolate URL resolution, header merge, verdicts, and outcome classification in `pure.bend`. Runtime requests use the same definitions, and proofs import no foreign effects. Import pure helpers and `Verdict` from `pure.bend`.
- Gateway and Runner examples: use current HTTP, Camber, Hairpin, and Webhooks types. Remove the completed HTTP consumer pin exceptions.
- `runner` 0.22.0.3: publish the webhook example guidance with matching current HTTP, Hairpin, and Webhooks versions.
- `jwt` 0.16.0.0: use the published Hairpin and HTTP releases with matching types.
- `llm` 0.18.0.0: use the published Hairpin and HTTP releases with matching types.
- `oauth2` 0.16.0.0: use the published Hairpin and HTTP releases with matching types.
- `sigv4` 0.16.0.0: use the published Hairpin and HTTP releases with matching types.
- `webhooks` 0.16.0.0: use the published Hairpin and HTTP releases with matching types.
- `camber` 0.19.0.0: use published HTTP 0.45.0.0 types.
- `hairpin` 0.18.0.0: use published HTTP 0.45.0.0 types.
- `text` 0.2.2.2: pack exact collision-fallback keys four octets per list cell. Keep partial words and byte lengths exact, and retain both owned buffers.
- `storage` 0.12.0.0: verify local sync and collection with payload-free digest indexes. Stream missing encoded objects in 64 KiB pieces and keep collection fail-closed.
- `storage` 0.11.0.0: use HTTP 0.45.0.0's context-aware owned response loop for file-backed origins. Remove the duplicate connection loop without changing object routes or status codes.
- `http` 0.45.0.0: pass server context to owned streaming response handlers and completion observers. Keep affine body state and HTTP connection lifecycle in the shared loop.
- `f32array` benchmark: measure tensor-load peak RSS on Linux with GNU time while retaining the macOS path. Keep runtime allocation counters and their interval unchanged.
- `f32array` 0.2.4.0: add bounded four-lane compensated sum and dot with a fixed pure merge order. Keep element-order compensation and fast pairwise reductions unchanged.
- `commands` 0.6.0.1: reduce BLOB column continuation dispatch without changing owned bytes or failure handling. Attribute native range closure calls and separate pure decision work.
- `runner` 0.22.0.2: report the first undecodable record's frame offset and zero-based index during read-only inspection. Check native and Bun diagnostics without changing source files.
- `crdt` 0.2.3.3: prove canonical keyed merge commutativity, associativity, and idempotence as stored-state equality. Keep raw pointwise laws.
- `crdt` 0.2.3.2: prove exact keyed totals respect valid-state order and cannot decrease after merge or a successful increment. Document the validity and comparator assumptions.
- `runner` 0.22.0.1: adopt the current Time and Webhooks releases with matching Hairpin and HTTP models.
- Gateway examples: complete the Time consumer re-pin waves and remove their final pin exceptions.

- `jwt` 0.15.0.1, `llm` 0.17.0.1, `oauth2` 0.15.0.1, `sigv4` 0.15.0.1, and `webhooks` 0.15.0.1: adopt matching published HTTP, Hairpin, and Time types.
- `authz` checks and Camber public examples: use the current published Camber release.

- `camber` 0.18.0.2, `hairpin` 0.17.0.1, and `storage` 0.10.0.1: share the published HTTP 0.44.0.2 and Time 0.3.0.3 types. Camber also adopts Notch 0.4.0.3.

- `http` 0.44.0.2: use Time 0.3.0.3 for pure models and runtime clock adapters.

- `notch` 0.4.0.3: adopt Time 0.3.0.3.
- `cache`, `protobuf`, `scheduler`, `wire`: use Time 0.3.0.3 in checks, benchmarks, and clock helpers.

- `time` 0.3.0.3: document matching pure clock types for HTTP and Hairpin.
- `camber` 0.18.0.1: correct the published Notch pin and remove obsolete consumer migration guidance.


- `runner` 0.22.0.0: adopt current Time and the published Webhooks, Hairpin, and HTTP model types in the signed-delivery example.
- Gateway repository examples adopt the published Camber and Hairpin releases and current HTTP pure models and runtime effects. Remove the final old HTTP and consumer pin exceptions.

- `jwt` 0.15.0.0: adopt the published Hairpin and HTTP pure response types for JWKS requests.
- `llm` 0.17.0.0: adopt the published Hairpin and HTTP split API. Consume each drained stream piece before the next read.
- `oauth2` 0.15.0.0: adopt the current Hairpin, HTTP pure responses, and pure model clocks.
- `sigv4` 0.15.0.0: adopt the current Hairpin, HTTP pure response types, and Time release.
- `webhooks` 0.15.0.0: adopt the current Hairpin, HTTP split API, and pure model clocks.
- `authz` and Camber public examples: adopt the published Camber release and matching HTTP model imports.

- `camber` 0.18.0.0: adopt the current HTTP pure model, runtime API, Time clocks, and Notch release.
- `hairpin` 0.17.0.0: use the current HTTP pure response, error, cookie, and retry types beside runtime client effects.
- `storage` 0.10.0.0: adopt current HTTP model and transport types while preserving streamed object and origin handling.

- `archive` 0.7.0.1 and `http` 0.44.0.1: adopt zlib 0.7.0.2 symbol arithmetic before the HTTP consumer release waves. Remove the old zlib pin exception.

- `runner` 0.21.0.1: prove that reserved pool units equal live flights after every event prefix. Preserve initial id uniqueness through claims, cancellation, completion, and retry, and derive the live-attempt capacity bound. Publish the documented accounting assumptions; runtime behavior is unchanged.

- `runner`: use `bend-kit-webhooks@0.14.0.2` in the webhook example and remove the old pin exception. Keep the published package unchanged.

- `notch` 0.4.0.2: adopt Time 0.3.0.2 with isolated pure clock types.
- `cache`, `protobuf`, `scheduler`, `wire`: adopt Time 0.3.0.2 in checks, benchmarks, and clock helpers outside their published files.

- `sigv4` 0.14.0.3: isolate pure S3 XML parsing and prove namespace, nesting, entity, comment, CDATA, malformed response, error, and list fixtures. Keep public runtime response types and signing checks.

- `llm` proofs: add parameterized chunk-list and octet-feed composition, split-CRLF state preservation, and persistent event IDs. Keep runtime behavior and the published version unchanged.

- `jwt`: prove claim-time and leeway boundaries for every `U32` timestamp. Compare sums in `Nat` to cover wrapped subtraction. Keep runtime behavior and the published version unchanged.

- `redis` 0.5.0.0: retain RESP parser phases and aggregate frames across chunked reads. The public `Reader` now wraps the pure reader state.

- `stream` 0.5.0.1: prove general chunk intervals, bounded non-probe requests, and EOF/probe/forward decisions. Select probes with the same zero flag used by the proofs.

- `http` 0.44.0.0: adopt DNS 0.8.0.0 and keep resolver calls on `dns.bend`.
- `postgres` 0.4.0.0: adopt DNS 0.8.0.0 and keep resolver calls on `dns.bend`.
- `redis` 0.4.0.0: adopt DNS 0.8.0.0 and keep resolver calls on `dns.bend`.

- `storage` 0.9.2.0: select named roots and collect their closure under one exclusive lock with `Disk.collect_named`. Keep explicit retained-root collection.

- `storage` 0.9.1.1: use macOS full synchronization before publication and after directory changes. Keep Linux fsync barriers and check failed full-sync publication.

- `storage` 0.9.1.0: validate and fence named roots with bounded file reads. Keep metadata only and sync each shared object once before root publication.

- `text` 0.2.2.1: construct a Myers meeting point only after the frontiers overlap. Preserve shortest scripts and packed collision checks.

- `storage` 0.9.0.0: serve digest-addressed HTTP objects from owned files with 64 KiB reads. Mount the new write handler with `Transport.server.run`; preserve ingress, keep-alive, and shutdown checks.

- `runner` 0.21.0.0: adopt journal 0.4.0.0 for runtime IO and pure replay benchmarks. Remove the old journal pin exception.

- `zlib` 0.7.0.2: replace per-match length and distance list scans with bounded symbol arithmetic. Preserve compressed bytes and match choices.

- `archive` 0.7.0.0 and `http` 0.43.0.0: adopt zlib 0.7.0.1 run-length headers, deferred lazy-match reuse, and reader order tracking. Remove the old zlib pin exception.

- `zlib` 0.7.0.1: adopt `bits` 0.4.0.0 reader order tracking and remove the old dependency pin exception.

- `f32array` 0.2.3.0: add pure `sum.compensated` and `dot.compensated` with element-order Neumaier accumulation. Preserve the fast pairwise calls.

- `hash` checks: cover SipHash-2-4 length-byte wraps at 255, 256, 257, 511, 512, and 513 bytes against libsodium 1.0.22 in Bun and native checks.

- `commands` 0.6.0.0: profile bounded range transactions and reuse the range statement. Reset it after success or overflow. Add the range handle to `Store`.

- `http` 0.42.0.0: adopt HTTP/2 consumption-driven receive credit. Release buffered chunks after acceptance and streamed chunks on the next read. Return discarded credit once when a session goes back to the pool.

- `runner` 0.20.2.0: inspect current-format journals read-only with an application payload decoder. Return pre-recovery state and an explicit torn suffix without changing source bytes.

- `runner` 0.20.1.4: prove that arbitrary accepted snapshots have well-formed dead-ticket tries and that crash recovery preserves them.

- `crdt` 0.2.3.1: prove keyed counter reflexivity, transitivity, canonical antisymmetry, and merge monotonicity with explicit comparator assumptions.

- `crdt` 0.2.3.0: add `KCounter.value_exact` for unbounded totals, prove its sum for every keyed state, and benchmark exact reads against Rust.

- `runner` 0.20.1.3: prove pool bounds, flight removal, cancellation, and one-shot settlement across retry requeues.

- HTTP smoke checks: inject compiler, readiness, serving, rejection, request stream, and response writer failures in both runtime lanes. Check failure status, lane ordering, and server cleanup in required CI.

- `webhooks` 0.14.0.2: isolate header parsing, timestamp checks, and signature framing in `pure.bend`. Check all existing laws without foreign effects. Preserve the runtime API.

- `oauth2` 0.14.0.2: isolate forms, token codecs, expiry checks, authorization URLs, and callback state proofs in `pure.bend`. Preserve the runtime API and all law claims.

- `http` 0.41.0.0: move the pure HTTP model, codecs, framing, redirects, retries, and cookies to `pure.bend`. Keep serving and client IO in `http.bend`. Check every existing law without foreign effects.

- `time` 0.3.0.2: isolate duration, calendar, formatting, and timezone proofs from foreign clocks in `pure.bend`. Preserve the runtime API and all law claims.

- `sigv4` 0.14.0.2: isolate canonical requests, signing strings, authorization headers, and presign queries in `pure.bend`. Check all existing laws without foreign effects. Preserve the runtime API.

- `llm` 0.16.0.2: isolate request and response codecs, stream event decoding, and retry status policy in `pure.bend`. Check all existing laws without foreign effects. Preserve the runtime API.

- `jwt` 0.14.0.2: isolate encoding, parsing, claim checks, and JWKS key selection in `pure.bend`. Check all existing laws without foreign effects. Preserve the runtime API.

- `redis` 0.3.1.3: isolate the RESP3 codec and incremental reader in `pure.bend`. Check all existing laws without foreign effects. Preserve the public Redis API.

- `websocket` 0.4.1.5: isolate handshake validation, the frame codec, and message assembly in `pure.bend`. Check all existing laws without foreign effects. Preserve the public WebSocket API.

- `stream` 0.5.0.0: move pure read decisions and chunk validation to `pure.bend`. Keep file and socket effects in `stream.bend`. Preserve all laws and transfer behavior.

- `dns` 0.8.0.0: move the pure codec and host lookup model to `pure.bend`. Keep resolver IO in `dns.bend`. Isolate existing laws and proofs from foreign effects and migrate local callers.

- Re-pin waves flag root dependency guidance and stale package README prose for manual review. Show current entry-file pins to distinguish migrated consumers from consumers waiting for a publish.

- `storage` 0.8.2.0: coordinate writers and exclusive maintenance with nonblocking process-owned filesystem locks. Release locks on completion, errors, and process termination.

- `runner` checks: cover a failed journal reopen after snapshot replacement. Keep the original error, refuse appends to the old journal, and recover acknowledged jobs from the snapshot.

- `storage` 0.8.1.0: sync object and root contents before atomic rename, then sync both directories. Validate root closures before publication. Check injected failures at each persistence boundary in native and Bun lanes.

- Pin checks and re-pin waves include the protobuf generator and benchmark import templates. Keep evidence files unchanged and align the generator's default runtime with the current version.

- `text` 0.2.2.0: add pure packed-input line diff with owned buffers and byte-range edits. Verify hash matches and fall back to exact octet comparison on collisions. Keep the String API unchanged.

- `template` 0.3.1.0: add UTF-8 packed output with `render_bytes` and `render_bytes_with`. Keep the text API and pure proofs. Check both output paths against the Mustache spec and non-ASCII fixtures.

- `storage` 0.8.0.0: move the pure model, digest ordering, and encoding helpers to `pure.bend`. Keep hashing and disk IO in `storage.bend`. Isolate all existing laws and proofs from foreign effects and migrate local callers.

- `storage` 0.7.0.1: retain HTTP failure causes and host error details. Include the claimed object digest in request, stream, and non-200 status errors without changing `S.Run`.

- `storage` 0.7.0.0: stream HTTP objects into owned temporary files. Validate SHA-256 and canonical encoding before atomic publication. Keep only links in the sync index. Check 17 MiB transfers, truncation, tampering, and cleanup in Bun and native lanes.

- `storage` 0.6.1.0: reuse one owned HTTP pool across a sync. Close it on success and failure. Check connection reuse and closure on loopback.

- `journal` 0.4.0.0: move framing, recovery, and the list model to `pure.bend`. Keep file operations in `journal.bend` so proof imports do not reach foreign effects.

- `zlib` 0.7.0.0: reuse the deferred lazy match instead of searching its hash chain twice. Add the match length and distance to the internal encoder state.

- `zlib` 0.6.1.0: trim dynamic Huffman alphabets, encode code-length runs with symbols 16–18, and choose blocks with the full header bit cost.

- `bits` 0.4.0.0: track the last successful read order and align field and Huffman reads on an order switch. Preview aligned bits without moving the reader. Preserve position and order on failed reads. Add the order field to the `Reader` constructor.

- `f32array` 0.2.2.0: read F32 and BF16 tensors into an existing destination range. Retain both handles on errors, reject invalid ranges before writes, and document partial IO writes. Check NumPy fixtures and measure load time and peak memory against allocation plus copy.

- `f32array` 0.2.1.2: combine the lowest pair of 16-cell reduction blocks directly. Preserve the addition order, pure proof imports, and writable returned arrays. Measure sum and dot times and float64 errors on positive, cancellation, and mixed-scale inputs.

- `hash` checks: compare all 64 SipHash-2-4 reference vectors in Bun and native CI. Check byte-string parity and nonzero bytes past each logical length. Keep the six existing laws and the separate benchmark.

- `commands` benchmark: time eight-row bounded reads and overflow rollbacks against small and large unrelated tables in Bend, C, Rust, Bun, and Python. Check ordered row hashes and failed-command retries.

- `http2` 0.6.0.0: add consumption-driven receive credit with partial releases, padded chunk capacity, and connection-only credit after completion or cancellation. Migrate the live consumer.

- `runner` 0.20.1.2: add an offline legacy-journal converter with caller-supplied payload codecs. Preserve the source, validate CRC framing, and publish the new path only after conversion finishes.

- `runner` 0.20.1.1: prove that every successfully decoded snapshot has a well-formed breaker trie and that recovery preserves it. Document the decoder and recovery invariants.

- `crdt` 0.2.2.1: prove PN-Counter state-order reflexivity, transitivity, valid-state antisymmetry, and merge monotonicity. Distinguish state order from signed-value order in the package README.

- `crdt` 0.2.2.0: add exact PN-Counter reads with unbounded totals and signed `Nat` magnitudes. Keep the checked U32 read unchanged.

- `runner` proofs: prove that a successful revive replaces any retry entry with zero failures and its new start deadline. Prove the same retry-map update after journal replay under the codec round-trip hypothesis.

- `runner` 0.20.1.0: prove pool accounting for arbitrary claims, live cancellations, and finish orders. Keep cancelled flights reserved until their one-shot finish.

- CI: use Bend 2.0.40 so new hub packages include their README. A change to a published README needs a new package version.

- `http` local serving smokes: run shared serving, rejection, streamed request, and response writer assertions in native and JavaScript lanes on Linux and macOS arm64.

- `hairpin` checks: hold all eight former listener ports open during native and JavaScript package acceptance on Linux and macOS arm64.

- `camber` deployment: run the guarded eight-case launchd acceptance matrix on scheduled or manually dispatched macOS arm64 CI. Pin Bend and Bun, and upload fresh passing and adverse receipts.

- `http` local serving smokes: bind live listeners on port 0 and report their bound ports to the serving, rejection, request stream, and response writer clients.

- `hairpin` checks: bind every package listener on port 0 and pass its bound port to clients and cookie checks. Keep the scripted attempt assertions.

- CI: require actionlint 1.7.12 with ShellCheck 0.11.0 when workflows change. Check lint selection, shell-warning detection, and required-gate failure handling.

- `gateway` and `runner` examples and checks: complete the Wire 0.4.8.1 re-pin waves with HTTP 0.40.0.1, Camber 0.17.0.1, Hairpin 0.16.0.1, and Webhooks 0.14.0.1. Update the Time README's HTTP pin and remove the completed pin exceptions.

- `jwt` 0.14.0.1, `llm` 0.16.0.1, `oauth2` 0.14.0.1, `sigv4` 0.14.0.1, and `webhooks` 0.14.0.1: share HTTP 0.40.0.1 and Hairpin 0.16.0.1. Re-pin Authz checks and manual Camber consumers to Camber 0.17.0.1.

- `camber` 0.17.0.1, `hairpin` 0.16.0.1, and `storage` 0.6.0.1: use HTTP 0.40.0.1 and Wire 0.4.8.1's bounded TLS close drain.

- `http` 0.40.0.1, `postgres` 0.3.1.2, and `redis` 0.3.1.2: share DNS 0.7.1.2 and Wire 0.4.8.1's bounded TLS close drain.

- `dns` 0.7.1.2 and `websocket` 0.4.1.4: use Wire 0.4.8.1 and its bounded TLS close drain.

- `wire` 0.4.8.1: half-close TLS writes and drain pending inbound records for at most 250 ms before closing. Preserve sent bytes on Linux when TLS 1.3 session tickets remain unread. Check exact sends and bounded closure in native and JS.

- `stream` 0.4.1.1: use Wire 0.4.8.1's bounded TLS close drain. Require live binary file, TCP, and verified-TLS acceptance in native and JavaScript lanes on Linux and macOS arm64. Keep strict assertions and enforce the 20 GiB process-tree memory ceiling.

- `camber` deployment: derive fresh receipt versions from consumer imports and check import changes without starting services. Update current host instructions and preserve historical evidence.

- `hairpin` checks: require native and JavaScript package acceptance on macOS arm64 for Hairpin changes. Keep Linux and CA gates, verify the exact PR head, and enforce the 20 GiB native compiler memory ceiling.

- `dns` checks: run the deterministic packet and IPv6 loopback acceptance in JavaScript with pinned Bun on Linux x64 and macOS arm64. Keep both native lanes.

- CI: pass selected sibling packages as an explicit argument array. Check empty, single, multiple, and full-repo pin selection, and pass workflow lint with ShellCheck enabled.

- `wire` checks: require CA and mTLS acceptance in native and JavaScript lanes on macOS arm64 for Wire changes. Keep Linux gates and verify the exact PR head.

- `hairpin` and `stream` checks: generate CA certificates with critical signing key usage. Verify TLS fixture chains, server purpose, and localhost hostnames in strict X.509 mode.

- `http` checks: require native package acceptance and native/JS startup sockets on macOS arm64 for HTTP changes. Keep Linux coverage and the 20 GiB memory ceiling.

- Re-pin tooling: add temporary exceptions for unchanged consumers when the current wave raises a package version. Check exception cleanup and preservation offline in CI.

- `gateway` and `runner` examples and checks: complete the HTTP 0.40.0.0 re-pin waves. Use Camber 0.17.0.0, Hairpin 0.16.0.0, and Webhooks 0.14.0.0 where needed. Update the Time README's HTTP version and remove the completed pin exceptions.

- `jwt` 0.14.0.0, `llm` 0.16.0.0, `oauth2` 0.14.0.0, `sigv4` 0.14.0.0, and `webhooks` 0.14.0.0: share HTTP 0.40.0.0 and Hairpin 0.16.0.0. Re-pin Authz checks and manual Camber consumers to Camber 0.17.0.0.

- `camber` 0.17.0.0, `hairpin` 0.16.0.0, and `storage` 0.6.0.0: use HTTP 0.40.0.0 and its native compression module.

- `dns` checks: resolve an IPv6 loopback fixture through the OS instead of a public hostname. Require the exact address and remove the macOS failure allowance.

- `http` checks: require CA and mTLS acceptance in native and JS lanes on macOS arm64 for HTTP changes. Keep the pinned compiler and the Linux gates.

- `http` and `wire` checks: generate CA certificates with critical signing key usage. Verify fixture chains, purposes, and server hostnames in strict X.509 mode, and use Python's default TLS verification for the delayed-upload regression.

- `storage` 0.5.2.0: add exclusive `Disk.clean_tmp` maintenance to reclaim abandoned temporary files without changing objects or named roots.

- `http` checks: run native package acceptance and native/JS startup socket checks in CI. Keep the 20 GiB compiler memory ceiling.

- `hairpin` and `webhooks` checks: compile CA request, CA stream, signature, and delivery cases in separate native programs to bound compiler memory. Keep every acceptance case.

- `archive` 0.6.0.0 and `http` 0.40.0.0: use zlib 0.6.0.0. Import its native module for compression effects and streaming decoders.

- `zlib` 0.6.0.0: isolate pure codec proofs from foreign effects. Breaking: import `native.bend` for native compression and streaming decoders.

- `http` checks: emit local, mTLS, and HTTP/2 pool acceptance programs separately. Keep every case in both native and JS lanes.

- `http` checks: read complete request bodies in the mTLS fixture before responding. Check a delayed chunked upload to prevent the server from closing TLS while the client still writes.

- `storage` 0.5.1.1: isolate object and root writes with exclusive temporary files. Keep publication atomic across writers and remove owned temporary files after errors.

- `llm` 0.15.0.1 and `camber` 0.16.1.1: format JSON integers directly as packed decimal bytes. HTTP upload checks and benchmarks use the same byte formatter. Keep decimal headers, paths, and logs as text.

- `gateway` 0.5.0.0 and `runner` 0.20.0.0: complete the byte proof re-pin waves. Use the current published cache, Camber, collection, encoding, file, Hairpin, HTTP, journal, scheduler, time, and webhook types. Remove the completed re-pin exceptions.

- `jwt` 0.13.0.0, `llm` 0.15.0.0, `oauth2` 0.13.0.0, `sigv4` 0.13.0.0, and `webhooks` 0.13.0.0: share HTTP 0.39.2.0, Hairpin 0.15.0.0, and the proof-bearing byte type. Re-pin the Authz check and manual Camber consumers to Camber 0.16.1.0.

- `camber` 0.16.1.0, `hairpin` 0.15.0.0, and `storage` 0.5.1.0: use HTTP 0.39.2.0 and the current published byte, JSON, encoding, file, collection, logger, and time types.

- `archive` 0.5.2.0, `http` 0.39.2.0, `postgres` 0.3.1.1, `redis` 0.3.1.1, and `stream` 0.4.1.0: use the current published byte, DNS, HTTP/2, decimal, compression, hash, file, and time types.

- `cache` 0.3.2.0, `commands` 0.5.1.0, `crdt` 0.2.1.1, `f32array` 0.2.1.1, `journal` 0.3.1.3, `migrate` 0.4.1.0, `notch` 0.4.0.1, `planner` 0.5.1.0, `protobuf` 0.2.2.0, `regex` 0.9.0.1, `scheduler` 0.4.4.0, and `zlib` 0.5.3.0: use the current published sibling types in the second byte proof wave.
- `protobuf` generator and benchmark fixtures: emit bytes 0.3.3.1 and f64 0.1.4.0 imports so generated codecs use the runtime's types.

- `bits` 0.3.0.1, `cbor` 0.3.0.1, `csv` 0.3.0.1, `dns` 0.7.1.1, `files` 0.4.0.1, `hash` 0.3.2.2, `http2` 0.5.0.2, `multipart` 0.3.0.2, `process` 0.5.2.1, `property` 0.4.0.1, `tar` 0.3.0.1, `time` 0.3.0.1, and `websocket` 0.4.1.3: use the proof-bearing bytes 0.3.3.1 release.
- `json` 0.7.3.0 and `stats` 0.1.8.0: use the f64 0.1.4.0 decimal fast paths.

- `camber` 0.16.0.3: use HTTP 0.39.1.0 types so published consumers can observe retained listener ports.

- `camber` manual probes and benchmarks: bind port 0 and connect to the retained listener's reported port. Use public HTTP startup instead of harness-only startup adapters. Preserve historical evidence. Close finite HTTP probe listeners before joining held connections, and return their cleanup future.

- `http` 0.39.1.0: start servers with the retained Wire listener and observe the actual bound port through `server.port`. Check port-0 startup and serving in native and JS lanes.

- `template` 0.3.0.0: render sections directly onto the output suffix and stop context lookup at the first match. Evaluate costly branches lazily. Reduce 100 renders from 104.1 ms to 67.7 ms, below chevron's 91.2 ms. The internal `go` and `first` helper signatures change; documented entry points stay unchanged.

- `markdown` 0.3.10.0: compare CommonMark and GFM cases with cmark-gfm. Fix email and URL boundaries, nested email links, task-marker whitespace, table/setext precedence, and redundant strong tags in GFM output.

- `process` 0.5.2.0: add `wait.deadline` with a reusable logical wait result after timeout, and `kill` for a general positive PID. Keep process-group selectors invalid. Test both wait paths, cached status, signal status, and unrelated children.

- `hash` 0.3.2.1: hash long CRC-32 inputs in 16-byte steps and inputs below 32 bytes by words. Paired native runs reduce the 16 MB checksum from 6.41 ms to 4.25 ms. Keep all checksum values unchanged.

- `storage` 0.5.0.0: hash packed file bytes once during Blob construction and reuse the canonical digest during commit. Blob constructors and decode now return Run. Keep Tree and Obj reusable. Breaking.

- `runner`, `gateway`, and `authz`: use bend-mathlib 0.8.0.0 in their laws and proofs. Replace runner's internal Nat contradiction helper with the public Bool lemma. No runtime or published-file change.

- `f64` 0.1.4.0: use certified cached-power intervals for decimal parsing and shortest printing. Keep exact big-integer fallbacks and Python-compatible text. Measure 159x faster printing and 30x faster parsing on the fixed corpus.

- `storage` 0.4.1.0: sync stores over HTTP(S) by walking immutable objects from a known root. Serve `GET /objects/<digest>` with HTTP 0.39.0.0. Check every fetched object through disk ingress. Test partial, repeated, repaired, missing, and tampered transfers on a port-0 loopback server.

- `zlib`: compare decoded results as structural Bytes in all laws, including the canonical buffer layout. Remove the text conversion workaround. No runtime change.

- `journal` 0.3.1.2: compute the list-model CRC with the hash byte table instead of eight bit steps per octet. Import hash 0.3.2.0.

- `zlib` 0.5.2.0: encode 32 KiB DEFLATE blocks with dynamic Huffman trees and lazy matching. Keep fixed codes when their bit cost is lower. Import bits 0.3.0.0 and use Nat reader positions.

- `bits` 0.3.0.0: use Nat bit positions through the Bytes length limit, including streams past 512 MiB. Reader skip counts, remaining counts, and returned positions are Nat. Preserve two-word field windows and prove read-after-write with room below 2^35. Breaking.

- `f32array`: replace get-after-set, lane-after-put, and little-endian Bytes round-trip fixtures with universal structural claims and proofs. The Bytes claim requires length below 2^30 and includes NaNs. No runtime change.

- `bits` 0.2.1.0: a write in the other bit order than the last write first pads to a byte boundary. Before, a switch inside a byte could set bits of the earlier field. Streams in one order do not change.

- `f32array` 0.2.1.0: read exact F32 and BF16 tensors at 64-bit byte offsets without moving the file position. Preserve BF16 bits on native; the JS lane retains Bend's existing NaN canonicalization limit.

- `f32array` 0.2.0.0: use blocked pairwise sums and dot products. Add zero-copy CPU fork-join reductions in `parallel.bend`, with measured task cutoffs and float64 errors. Move file reads to `io.bend` so proofs import no effects. Addition order and file-read import paths change. Breaking.

- `bits` 0.2.1.1: prove read-after-write for every width from 0 to 32, every U32 value, and every same-order prefix within the stated position bound. Preserve writer capacity and zero-suffix invariants. Grow the writer by adding a zeroed subtree instead of copying the buffer.

- `bits` 0.2.0.0: measure dynamic Huffman table builds and use a nine-bit root with secondary tables for long codes. The `Huff` constructor now owns two arrays. Breaking.

- `bits` 0.1.1.0: build canonical writer codes from lengths or symbol/length pairs, without a decode table. Write each code in either stream order and prove every small and fixed DEFLATE code decodes back.

- `hash` 0.3.2.0: add SipHash-2-4 over bytes and byte strings. Share the round-count core with SipHash-1-3 and keep its outputs unchanged. Check the paper's reference vectors and compare the new benchmark row with libsodium.

- `hash` 0.3.1.0: add `W64.of` and `W64.hi` to construct 64-bit seeds and keys and read both halves without matching the constructor.

- `llm` 0.14.1.0: return a refused stream's connection to the client pool after its error body is drained. Keep incomplete and failed drains out of the pool.

- `collections` 0.1.6.0: prove that ordered-map deletion removes the selected key and preserves lookup at every unequal key, for any total-order comparator on a search tree. No runtime change.

- `commands` 0.5.0.0: let commands select exact keys or a bounded half-open key range with one indexed SQLite scan. Reject oversized ranges instead of giving `decide` partial state. The read callback now returns `Read`. Move the unchanged `step` and its types to pure `model.bend`, so the five laws import no effects. Breaking.

- `process` 0.5.1.1: use the standard spawn directory action for macOS 26 deployment targets and glibc 2.44 or later. Keep the extension for older targets. No API change.

- `http` 0.39.0.0: stream HTTP/2 response DATA over pooled sessions, negotiate h2 for fresh streams, and cancel unfinished streams before returning the session. Collect incremental HTTP/2 events for buffered fetches. Stream transport records change. Breaking.

- `http2` 0.5.0.0: emit stream-tagged informational headers, final headers, DATA chunks, trailers, and completion without retaining response bodies. Add stream cancellation that preserves the session, HPACK state, and connection credit for in-flight frames. Breaking.

- `runner` 0.19.0.0: encode breaker targets as a u32 octet length and UTF-8, shared by records and snapshots. Break records use tag 13 and snapshots use tag 14. Old tag 10 records and tag 7 snapshots need an offline migration before upgrade. Breaking.

- `runner` 0.18.0.0: prove that replay restores each target's last breaker state and that recovery preserves open cooldowns and closed failure windows while clearing half-open probes. Use the checked collections hash trie for breakers; the pure state representation changes, but the journal format stays compatible. Breaking.

- `migrate` 0.4.0.0: prove record round trips without a decimal hypothesis. Use the shared bytes codec and theorem, with a canonical digit-count check that preserves strict decimal input. Remove `u32.text` and its duplicate codec helpers; callers use `Bytes.u32.show`. Breaking.

- `json` 0.7.2.1 and `encoding` 0.5.0.1: import the proof-bearing `bytes` 0.3.3.1 release so their byte types match migrate's decimal proof. No runtime API change.

- `bytes` 0.3.3.1: publish the reusable decimal round-trip proof beside the unchanged runtime codec. Packages can use an optional `publish.bend` to include proof modules without importing them at runtime.

- `lemmas` 0.1.5.1: prove that adding one equals `U32.inc`, including wraparound. `bytes` proves the decimal read/show round trip for every U32 without a runtime change.

- `lemmas` 0.1.5.0: export the U32 maximum bridge, algebra, and order proofs from `crdt`. G-Counter, K-Counter, and PN-Counter proofs use the shared lemmas. `collections` no longer imports `lemmas`, so it needs no re-pin.

- `jwt` 0.12.0.1, `llm` 0.14.0.1, `oauth2` 0.12.0.1, `sigv4` 0.12.0.1, and `webhooks` 0.12.0.1: import `http` 0.38.6.1 and `hairpin` 0.14.1.1, so they build on Bend 2.0.40. The camber examples and the authz check import `camber` 0.16.0.2. No API change.

- `crdt`: prove universal reflexivity, transitivity, antisymmetry on valid G-Counter states, and merge monotonicity. No runtime change.

- `crdt` 0.2.1.0: add a PN-Counter with checked signed values, validated CBOR states, and universal merge and convergence proofs built from the G-Counter laws.

- `runner` 0.17.1.0: add `ask.revive`, `ask.purge`, and `ask.purge.all` for other fibers. Revive adds one claim to the current round. Each ask answers after its journal record is durable, or fails when the runner closes.

- `runner` 0.17.0.2: prove that reviving an abandoned ticket restores its payload at the requested deadline and removes its grave. Prove that reviving an id that is not dead leaves the state unchanged. Skip dead-trie deletion for an absent id, so that no-op also preserves noncanonical trie shapes.

- `runner` 0.17.0.1: model claims and finishes as a pure event fold. Prove the capacity bound for every prefix and finish order, fixed capacity, queue/flight agreement, one-unit release, and duplicate-finish idempotence. Use the model's release transition in the runtime.

- `hairpin` 0.14.1.1 and `camber` 0.16.0.2: import `http` 0.38.6.1, so they build on Bend 2.0.40. No API change.

- `runner` 0.17.0.0: move pure state, retry decisions, and record codecs to `model.bend`. Runtime entry points stay in `runner.bend` and use the shared model. Laws and proofs import only the model, so the proof gate needs no foreign-code exception. Import pure types and operations from `model.bend`; the old entry-module exports are removed. Breaking.

- `http` 0.38.6.1 and `runner` 0.16.0.1: rename internal constructors that Bend 2.0.40's Base also declares. `http`'s admission `Lost{}` is now `Unjoined{}`, and `runner`'s compaction `Lost{err}` is now `Stranded{err}`. Under Bend 2.0.40 the old names fail the check with "duplicate declaration: Lost". No API change.

- `camber` 0.16.0.1: reuse JSON's strict unique-key parser for typed inputs. Remove the local duplicate-key walker. Keep status codes, decoded-key comparison, and the caller's depth cap unchanged.

- `camber` 0.16.0.0: move pure owner accounting to `ledger.bend` and prove its fresh-return rejection, full-pool rejection, lend/return counts, and capacity bounds. Import ledger operations from that module; the old entry-module ledger exports are removed. Actor-facing `Counts` and owner behavior stay unchanged. Breaking.

- Benchmarks: stop the integer and resources clocks before checksum output. Keep Unicode input size fixed across languages. Remove the protobuf scaling table whose command and versions were not recorded.

- `text` 0.2.1.1: `wrap` adds a non-ASCII word's width to the line's width whenever a cluster boundary falls between the line and the joining space, which fails only after a Prepend character. It segments just the space and the word, not the whole line. A new `wrap_utf` bench of Cyrillic words takes 20.8 ms, down from 55.3 ms. Output does not change. No API change.
- `text` 0.2.1.0: add `diff_by(~A, ~eq, ~key, a, b)`, which runs Myers over `U32` keys and checks each matched pair with `eq`, and `fnv(s)`, a 32-bit FNV-1a string key. `diff_lines` uses them. Two unrelated 10,000-line lists of strings take 0.17 s with `diff_by`, against 2.1 s with `diff`. `wrap` measures a printable ASCII word by its length when the line ends in printable ASCII, then checks every line and falls back to measuring each line whole; the bench wrap takes 12.8 ms, down from 44 ms. Output does not change.
- `http`: check pooled fetches and complete chunked response streams through the authenticated TLS CONNECT relay. No API change.
- `http`: check a successful TLS upload through an authenticated CONNECT relay. Verify chunk framing and the exact body at the private-CA origin. No API change.
- `camber`: bind response and typed-input acceptance servers to port 0 and connect to the port each server reports. Keep the listener open through readiness and serving.

- `runner` 0.15.0.1: sort each decoded snapshot bucket by id, then check adjacent ids for strict order. A bucket of k colliding ids takes O(k log k) instead of O(k²). Old unsorted snapshots still decode; re-encoding puts their bucket entries in id order. The fast check is proved to imply the existing dead-ticket invariant.

- `runner` 0.16.0.0: import files 0.4.0.0 and check both size halves in compaction tests. Its metadata types change. Breaking.
- `storage` 0.4.0.0: import files 0.4.0.0 and reject a file above the U32 `Bytes` length limit before reading it. `info.size` now returns `Run(U32)`. Breaking.
- `planner` 0.5.0.0 and `stream` 0.4.0.0: import files 0.4.0.0. Its metadata types change. Breaking.
- `files` 0.4.0.0: `stat` returns size and whole Unix seconds as `(hi, lo)` U32 halves in `Info`, without 32-bit wrap. Negative times use 64-bit two's complement. Breaking.
- `http`: check streamed uploads with a client certificate, rejection without a certificate, and HTTPS proxy CONNECT authentication. No API change.
- CI: check prose and import versions in the root and package READMEs against each package's current `VERSION`, with `scripts/pins.allow` exceptions. Run the pin check on README-only pull requests.
- `text` 0.2.0.1: diff keeps the items and Myers' frontiers in arrays, updated in place, and `diff_lines` diffs FNV-1a hashes of the lines. If a hash collision matches two unequal lines, it diffs the strings instead. The bench diff of 10,000 lines takes 6.3 ms, down from 41.9 ms, and two unrelated 10,000-line lists of strings take 3.0 s, down from 6.9 s. Output does not change. No API change.
- planner 0.4.2.0: add `par.fast`, the parallel run model with statuses, the graph, and the stale set in ordered maps, with law `par_index`. `build` uses it and looks up tasks, stamps, and command output by index, so a run of 1,000 nodes takes about 10 ms instead of about 145 ms. Re-pin `process` to 0.5.1.0.
- `regex` 0.9.0.0: a leading `(?i)` matches the whole pattern case-insensitively, by RE2's simple Unicode case folding from Unicode 17.0 tables that `regex/fold.py` generates into `regex/fold.bend`. `(?i)` elsewhere, `(?i:...)` and other flags stay syntax errors. `find` and `is_match` skip chars that cannot start a match, look first for the literals every match must contain, and run a DFA without captures before the Pike VM; `regex/bench/README.md` has the times. `(?i)a` now compiles and the `Regex` record changes. Breaking.
- `process` 0.5.1.0: add `run.bounded` and `run.bounded.raw`, with a deadline, a per-stream output cap and a process-group kill, the classifiers `timed_out(timeout, code)` and `too_big(code)` with their laws, and `etimedout()`, the host's `ETIMEDOUT` (110 on Linux, 60 on macOS). The group is signaled only while the call holds the unreaped leader. Both targets own spawn, signal and reap; the JS target uses libc `posix_spawn` through `bun:ffi`. If anything else reaps the leader, or `SIGCHLD` is ignored, the call fails with `ECHILD` and signals nothing.
- planner 0.4.1.0: add `plan.fast` and `invalidate.fast`, which index sets and the graph in ordered maps, with laws `plan_index` and `stale_index`. `build` uses them, and a 1,000-node plan runs about 18 times faster.
- `planner` 0.4.0.0: `build` takes `jobs` and runs independent tasks at the same time, up to `jobs` at once. New laws prove, for every order in which commands finish, that a node runs only after its prerequisites succeed, that each command starts at most once, that no more than `jobs` run at once, that a stale node is never reused, and that a run that ends with nothing running gives every node a status. Breaking: `build` takes a fifth argument.
- `planner` 0.3.0.0: prove that `plan` never refuses, that a reported missing node is undefined and its chain is a real requirement path from a target, and that a reported cycle is a real cycle. The walk is now a recursive depth-first search with one level of fuel per node. The stack-walk helpers (`visit`, `Frame`, `enters`, `fuel`, `upto`) are gone. Breaking only for callers of those helpers.
- `planner` 0.2.0.0: `build` returns an `Outcome{node, status, ran}` for each planned node. `ran` holds the exit code and the last 4096 octets of stdout and stderr, or why the command did not start. Breaking: `build` returned `Entry<String>`.
- `text` 0.2.0.0: `lines` keeps each line's `"\n"`, so a missing final newline survives a line diff, and `unified` prints `\ No newline at end of file` as `diff -u` does. Breaking: `lines("a\n")` is `["a\n"]`, not `["a"]`. Diff strips the common prefix and suffix and uses Myers' linear-space middle snake: two unrelated 10,000-line inputs take 6.9 s and 9.8 MB, down from 51.2 s and 1.21 GB. Deletes come before inserts in each run of changes. `wrap` measures each candidate line whole, which fixes a line that a space plus VS16 made one column too wide, and every line is proved to fit or to be one grapheme cluster. Wrap takes 44 ms on the bench, up from 14 ms.
- `markdown` 0.3.9.0: image alt text writes a soft or hard line break as a space, as cmark does. `![a\nb](/u)` gave `alt="a\nb"` and now gives `alt="a b"`. No API change.
- `planner` 0.1.0.0: new package. `plan` gives the dependency closure of the targets in an order where prerequisites come first, or a missing node or a cycle. `invalidate` marks changed nodes and their dependents stale, and `exec` runs stale nodes, reuses the rest, and skips nodes whose prerequisites did not succeed. Laws prove the order, single selection, exact closure, cycle and missing-node rejection, complete and minimal invalidation, and that no dependent of a failure succeeds. `build` runs real commands with xxHash64 input stamps.
- `markdown` 0.3.8.0: find a reference link's raw label in time linear in the label, even when a code span, raw HTML, or an autolink inside it holds a `]`. One paragraph of 1600 lines of ``See [a `]` b] here.`` took 1152 ms and now takes 27 ms. The label scan steps over escapes, code spans, autolinks, raw HTML, and GFM extended autolinks as the inline scanner does. Output does not change. No API change.
- `markdown` 0.3.7.0: render unclosed inline HTML in time linear in the paragraph length. One paragraph of 1600 lines with an unclosed `<!--` on each line took 355 ms and now takes 11 ms. After a `<` fails to find `-->`, `?>`, `]]>`, or the `>` of a declaration, the scanner skips that search for the rest of the paragraph, as cmark does. Output does not change. No API change.
- `markdown` 0.3.6.0: match emphasis in time linear in the paragraph length. One paragraph of 1600 lines with two closers and no opener on each line took 843 ms and now takes 19 ms. The emphasis pass keeps an `openers_bottom` for each closer kind, as the CommonMark reference does, so a closer stops its search where an earlier one of its kind failed. Output does not change. No API change.
- `markdown` 0.3.5.0: render brackets in time linear in the paragraph length. One paragraph of 1600 lines with a shortcut reference link on each line took 785 ms and now takes 19 ms; a `]` with no open bracket took 237 ms and now takes 14 ms. The raw label of a reference link comes from a scan of the bracketed text, not from the lengths of two tails of the paragraph, and a `]` with no open bracket no longer walks the inlines before it. Output does not change. No API change.
- `text` 0.1.0.0: new package. Myers diff over any list, with line and code point helpers and `diff -U` output; Levenshtein distance; and greedy word wrap by display width that breaks long words between grapheme clusters. The diff round trip is proved for every input.
- `markdown` 0.3.4.0: render a GFM paragraph in time linear in its length. One paragraph of 1600 lines with an extended autolink on each line took 2069 ms and now takes 68 ms. A scheme autolink takes its scheme length from the scheme, not from the rest of the paragraph, and the table search no longer runs on a paragraph with no `|` or reverses the lines above each line. Output does not change. No API change.
- `markdown` 0.3.3.0: render raw inline HTML in time linear in the paragraph length. One paragraph of 1600 lines with two tags on each line took 3230 ms and now takes 23 ms. The raw HTML parsers return the length of the tag, so the scanner no longer measures the rest of the paragraph for each tag. Output does not change. No API change.
- `markdown` 0.3.2.0: render a paragraph in time linear in its length. One paragraph of 800 lines with a link on each line took 816 ms and now takes 27 ms. The emphasis pass no longer searches the whole stack for each closer, a link no longer walks every inline before it, and a reference label is computed only when the inline link fails. Output does not change. No API change.
- `stats` 0.1.7.0: seed integer square root from the input bit length, run four Newton steps, and certify the corrected result against both universal bounds. Keep the proved search for a failed certificate. The fixed workload takes 10.034 ms, down from 17.759 ms; results and the API stay unchanged.
- `stats` 0.1.6.0: prove gcd greatestness for every Nat common divisor and lcm minimality for every Nat common multiple, including zero inputs. Raise gcd fuel to 65 steps and prove the bound by halving the larger input after each pair of Euclid steps. Public results stay unchanged.
- `runner` 0.15.0.0: import `hairpin` 0.14.1.0, `http` 0.38.6.0, `journal` 0.3.1.1, and `webhooks` 0.12.0.0. A job that hands `Hairpin.outcome` to runner gets `Retry.Rejected` for a 4xx. Breaking.
- `lemmas` 0.1.3.0: prove Word shift and carry equations, multiplication modulo `2^n`, exact bounded U32 multiplication, and wrapped subtraction. Prove the U32 division-prefix invariant, quotient equation, remainder bound, and exact bridges to Nat division and remainder for every positive divisor.
- `stats` 0.1.5.0: prove universal gcd divisibility, lcm common-multiple results, and integer square-root bounds over Nat. The gcd fuel fallback returns `1`; U32 inputs finish before it. Integer square root adds each halved trial step instead of setting a bit. Public results stay unchanged.
- `jwt` 0.12.0.0, `oauth2` 0.12.0.0: import `hairpin` 0.14.1.0, `http` 0.38.6.0, and `json` 0.7.2.0. The hairpin and http types change, so this is breaking for callers that pass them.
- `llm` 0.14.0.0: import `hairpin` 0.14.1.0, `http` 0.38.6.0, `json` 0.7.2.0, and `retry` 0.3.0.0. A match on `Retry.Outcome` needs a `Rejected` case. Breaking.
- `sigv4` 0.12.0.0, `webhooks` 0.12.0.0: import `hairpin` 0.14.1.0, `http` 0.38.6.0, and `retry` 0.3.0.0. A match on `Retry.Outcome` needs a `Rejected` case. Breaking.
- `markdown` 0.3.1.0: render 2.3 times faster. The bench takes 135.2 ms for 10 renders, down from 311.8 ms; markdown-it-py takes 239.1 ms. The block parser, the HTML escape, and the URL encoder no longer build the branch that `Bool.pick` discards. Output does not change. No API change.
- `camber` 0.15.1.0: import `http` 0.38.6.0 and `json` 0.7.2.0. No API change.
- `hairpin` 0.14.1.0: import `http` 0.38.6.0 and `json` 0.7.2.0. No API change.
- `markdown` 0.3.0.0: add the GitHub Flavored Markdown extensions behind `to_html_with(Opts{safe, gfm}, s)`: tables, task list items, strikethrough, extended autolinks, and the tag filter. All 24 extension examples of the cmark-gfm 0.29 spec pass; plain and safe output do not change. `render` takes `Opts` in place of the safe flag. Breaking.
- `protobuf` 0.2.1.0: import `f64` 0.1.3.0 and `bytes` 0.3.3.0. The generator emits the same pins. No API change.
- `http` 0.38.6.0: import `json` 0.7.2.0 and `zlib` 0.5.1.1. No API change.
- `migrate` 0.3.1.0: import `json` 0.7.2.0. No API change.
- `template` 0.2.0.0: support partials. `render_with` takes a map of parsed partials; a standalone partial tag indents the partial, and nesting stops at 64 levels. `Node` gains `NPart`, so a match over `Node` needs a new arm. All 12 tests of the spec's partials file pass, as do the two partial tests in its delimiters file. Breaking.
- `markdown` 0.2.0.0: add `to_html_safe` for untrusted input. It renders as cmark does without `--unsafe`: raw HTML becomes `<!-- raw HTML omitted -->`, and a `javascript:`, `vbscript:`, `file:`, or non-image `data:` URL becomes empty. It matches cmark 0.31.2 on all 652 spec inputs. `render` takes the safe flag first. Breaking.
- `template` 0.1.1.0: support set-delimiter tags such as `{{=<% %>=}}`. The 12 delimiters tests of the Mustache spec that use no partials pass.
- `process` 0.5.0.1: reject `wait` PIDs outside 1..2147483647 before signed conversion or host waiting. Zero and wrapped negative selectors fail with `EINVAL`, without reaping another child. No new API.
- `stats` 0.1.4.0: select adjacent quantile ranks with stable three-way partitions, then use the same type-7 interpolation. Limit partition passes and sort the remaining bucket on exhaustion. Median takes 1.158 ms on 10000 values, down from 4.950 ms in the preceding run.
- `stats` 0.1.3.0: find histogram bins by binary search over array edges and update array counts. This takes O(k + n log k) time, not one scan per bin. Keep the closed last bin and all existing fixture results.
- `stats` 0.1.2.0: order gcd arguments before Euclid's loop and prove symmetry for every `U32` pair. The gcd and lcm divisibility laws and natural-number isqrt bounds remain unproved; their U32 arithmetic bridges did not close.
- `stats` 0.1.1.0: add population and sample standard deviation with the same empty and short-input cases as variance. Import `f64` 0.1.3.0.
- `json` 0.7.2.0: import `f64` 0.1.3.0. No API change.
- `f64` 0.1.3.0: add `F64.floor`, `F64.ceil`, and `F64.trunc` with signed zero, infinity, and quiet NaN results. Add `F64.to_u32`, which truncates toward zero and checks the range.
- `f64` 0.1.2.0: add `F64.sqrt`, correctly rounded to nearest, ties to even. It handles subnormals, preserves signed zero and positive infinity, and returns a quiet NaN for negative inputs and NaNs.
- `archive` 0.5.1.1: imports `hash` 0.3.0.4 and `zlib` 0.5.1.1, so CRC-32 checks run by slicing-by-8. No API change.
- `template` 0.1.0.0: new package. Mustache templates: variables, sections over lists and maps, inverted sections, comments, dotted names, and standalone lines. `{{name}}` escapes `&`, `<`, `>`, `"`, and `'`; `{{{name}}}` and `{{& name}}` do not. The context is a Base `Map`. It passes the 104 tests of the Mustache spec's interpolation, sections, inverted, and comments files that use no partials or set delimiters.
- `markdown` 0.1.0.0: new package. CommonMark 0.31.2 to HTML in pure Bend. All 652 spec examples pass; `LAWS.bend` proves 25 of them and 8 escaping cases.
- `journal` 0.3.1.1 and `zlib` 0.5.1.1: import `hash` 0.3.0.4, whose `crc32` runs by slicing-by-8. No API change.
- `stats` 0.1.0.0: new package. Sum, mean, population and sample variance, type-7 quantiles and the median, a histogram over edges, and least-squares linear regression over `bend-kit-f64` lists, plus `U32` gcd, lcm, and integer square root. Laws prove fixtures with exact expected values.
- `hash` 0.3.0.4: `crc32` takes a 64-bit lane per step by slicing-by-8, with four more 256-entry tables. The 16 MB bench takes 6.6 ms, down from 11.0 ms; 16 bytes hashed 100,000 times take 0.4 ms, up from 0.3 ms. An `Array` table measured slower than the `match` tables. Results do not change.
- `hash` 0.3.0.3: `crc32` takes a word per step by slicing-by-4, with three more 256-entry tables, as zlib does. The 16 MB bench takes 11.0 ms, down from 31.3 ms; 16 bytes hashed 100,000 times take 0.3 ms, down from 0.7 ms. Results do not change.
- `storage` 0.3.1.0: `Disk.checkout`, `sync`, and `Disk.collect` read only the objects their roots reach, through the new `Disk.fetch`; `sync` reads in the destination only the objects of the closure it holds. A checkout of a three-object root from a store of 1,316 objects takes under 1 ms, down from about 150 ms. A broken object that no root reaches no longer fails these calls, and `Disk.collect` deletes it. `Disk.load` still reads every object.
- `storage` 0.3.0.0: the disk layer names objects by `Digest`, a SHA-256 packed into eight `U32`s, in place of a 64-character hex `String`, and orders its index with `Digest.cmp`. `digest`, `commit`, `receive`, `sync`, `Disk.commit`, `Disk.checkout`, `Disk.collect`, and the root functions take or return `Digest`; `Digest.hex` and `Digest.read` convert at the edge. The `digest_cmp_` laws prove that `Digest.cmp` is a total order. A commit and load of 1,313 objects takes 34 ms, down from 49 ms. Breaking.
- `storage` 0.2.0.1: `encode` writes a file object's words once, shifted by the header length, instead of copying them into `Bytes` and appending them one octet at a time. Encoding all objects of the K = 32 bench takes 6 ms, down from 12 ms. `bench/split.bend` times each stage. No API change.
- `storage` 0.2.0.0: the disk layer keeps objects in `Index`, an ordered map from `collections` 0.1.5.0, so `get` and `put` take O(log n) comparisons. `Disk.load`, `receive`, and `Disk.receive` take and return an `Index` in place of a `Store`. The `index_` laws prove that `Index.of(xs)` answers `get`, `load`, `plan`, and `live` as the list store does, and `gc_has` proves that `Disk.collect` deletes what `gc` drops. A commit and load of 1,313 objects takes 51 ms, down from 176 ms.
- `runner` 0.14.0.0: imports `collections` 0.1.5.0 and `scheduler` 0.4.3.0. `gateway` 0.4.0.0: imports `collections` 0.1.5.0 and `cache` 0.3.1.0. Breaking: heap, map, ticket, and cache types come from the new versions.
- `cache` 0.3.1.0, `scheduler` 0.4.3.0, and `sigv4` 0.11.1.0: import `collections` 0.1.5.0. No API change.
- `lemmas` 0.1.2.0, `collections` 0.1.5.0, and `scheduler` 0.4.2.0: import `bend-mathlib@0.8.0.0`. `lemmas` proves eleven of its laws (`word_cmp_nat`, `u32_cmp_nat`, `u32_is_lt_nat`, `u32_is_le_nat`, `u32_is_eq_nat`, `double_inj`, `word_to_nat_inj`, `u32_to_nat_inj`, `word_sub_nat`, `u32_sub_nat`, `u32_from_to_nat`) by the same laws in mathlib's `u32.bend` and `nat.bend`; no statement changes. `collections/PROOF.bend` takes `u32_cmp_to_nat` and `u32_to_nat_inj` from `u32.bend` and no longer imports `lemmas`.
- `f64` 0.1.1.0: `F64.read` reads decimal text to the nearest double, ties to even, and `F64.show` writes the shortest decimal that reads back, in Python's `repr` format. Laws prove fixtures, including a tie, overflow, and the least subnormal. `text_check.py` compares both with Python's `float` and `repr` on random inputs.
- `runner` 0.13.0.2: after a round that did nothing, `drain` waits for a message only until the earliest pending ticket is due, when that comes before `idle` ends, so the job starts on time and not up to `idle` ms late.
- `http` 0.38.4.0: imports `dns` 0.7.1.0 and `zlib` 0.5.1.0. `postgres` 0.3.1.0, `redis` 0.3.1.0: import `dns` 0.7.1.0 and `wire` 0.4.8.0. `postgres` also imports `crypto` 0.2.2.2.
- `dns` 0.7.1.0, `websocket` 0.4.1.0: import `wire` 0.4.8.0. `multipart` 0.3.0.1, `websocket` 0.4.1.0: import `crypto` 0.2.2.2.
- `storage` 0.1.0.0: new package. An immutable content-addressed store for artifact trees: objects named by the SHA-256 of a canonical encoding, a store on disk, `sync` between two stores, ingress that checks each object against its digest, and collection from a frozen set of retained roots. Proved for every store and tree: a committed tree loads back from its root; a load from a valid store hashes back to its root; a plan exists exactly when the source can load the root, and applying it lets the destination load the root as the source does; a repeated transfer leaves the store unchanged; collection keeps every retained root loading; and ingress keeps a valid store valid and refuses a tampered object.
- `http` 0.38.3.0, `stream` 0.3.2.0: import `wire` 0.4.8.0. `http/check.bend` binds its loopback listeners with `Wire.listen`, and the `wire` test twin keeps only `test.udp6`.
- `hairpin` 0.14.0.0: imports `retry` 0.3.0.0. `Hairpin.outcome` gives `Retry.Rejected` for a client error, so `runner` does not count a 4xx against the target's breaker. Hairpin's own breaker reads `Retry.failed` of the outcome. `outcome_rejected` proves it for a 404 and a 400. Breaking: `Retry` types come from 0.3.0.0, and `Hairpin.counts` is gone; call `Retry.failed(Hairpin.outcome(idem, verdict, now))`.
- `zlib` 0.5.0.2: imports `bits` 0.1.0.1. `deflate`, `gzip`, and `zlib` return `Bytes` in the canonical layout, so `==` against `Bytes.from_string` of the same octets holds. `gzip_pinned` proves it.
- `bits` 0.1.0.1: `Writer.new` starts at one word, so `Writer.finish` returns the fewest 2^d words that hold the bytes. `finish_is_canonical` proves it on a fixture.
- `wire` 0.4.8.0: `listen` binds a TCP listener on a numeric IPv4 or IPv6 address and returns the bound port, so a check can listen on port 0 and connect to the port the OS picked.
- `zlib` 0.5.1.0: `gunzip` decodes every gzip member and joins the outputs, as `gzip -d` does (RFC 1952 §2.2). Bytes after a member that do not start another member make it `None`; before, they were ignored.
- `files` 0.3.1.0: `size64` and `read.words.at` give the size of an open file and read at a byte offset as two `U32` halves, `hi * 2^32 + lo`, so a file over 4 GiB can be sized and read. `read.words.at` does not move the file position.
- `runner` 0.13.0.0: imports `retry` 0.3.0.0. A `Retry.Rejected` attempt, a client error such as a 404, gives `Abandon{id, WhyFailed}`, and the target's breaker moves as on a success, so a run of client errors does not open it. `rejected_abandon`, `rejected_spares_breaker`, and `rejected_keeps_closed` prove it. The webhook example answers `Rejected` for a 4xx that will not change. Breaking: outcomes are `retry` 0.3.0.0 types.
- `retry` 0.3.0.0: `Rejected` is a client error. `plan` stops on it, and `failed` does not count it for the breaker. `plan_rejected_stops` and `rejected_not_counted` prove it. Breaking: a match on `Outcome` needs a `Rejected` case.
- `jwt` 0.11.0.1, `llm` 0.13.0.1, `oauth2` 0.11.0.1, `sigv4` 0.11.0.1, `webhooks` 0.11.0.1: import `http` 0.38.1.1 and `hairpin` 0.13.0.1, so a pooled request does not reuse a socket that the server closed. `jwt`, `oauth2`, `sigv4`, and `webhooks` also import `crypto` 0.2.2.2.
- `camber` 0.15.0.1, `hairpin` 0.13.0.1: import `http` 0.38.1.1, so a pooled request does not reuse a socket that the server closed.
- `bits` 0.1.0.0: new package. A bit reader and a bit writer over `Bytes`, LSB-first (DEFLATE) or MSB-first (JPEG), for fields of 0 to 32 bits, and canonical Huffman decode tables built from code lengths. Proved on fixtures: written fields read back in both orders, and the fixed DEFLATE code decodes all 288 symbols.
- `f32array` 0.1.0.0: new package. `F32Array` holds its elements in cells of eight `F32` values, one cell per `Array` slot: `new`, `get`, `set`, `slice`, `concat`, `map`, `fold`, `zip_with`, `add`, `mul`, `dot`, `sum`, and `max`, plus `from_bytes`, `to_bytes`, and `read` in little- and big-endian order. `sum`, `dot`, and `max` keep four running values. On 2^22 elements, `sum` takes 1.2 ms and `dot` 2.0 ms, against 2.1 and 2.4 ms for a plain C loop, and `map` and `add` are within 2x of C.
- `gateway` 0.3.0.0, `runner` 0.11.0.0: import `bytes` 0.3.3.0, `collections` 0.1.4.1, and the re-pinned `cache`, `camber`, `hairpin`, `http`, `journal`, `scheduler`, `time`, `files`, and `webhooks`. Every package in the kit now uses one version of each sibling. Breaking: sibling types come from the new versions.
- `protobuf`: the `protoc` plugin's generated code imports `bytes` 0.3.3.0 and, by default, `protobuf` 0.2.0.0.
- `jwt` 0.11.0.0, `llm` 0.13.0.0, `oauth2` 0.11.0.0, `sigv4` 0.11.0.0, `webhooks` 0.11.0.0: import `http` 0.38.0.0, `hairpin` 0.13.0.0, `bytes` 0.3.3.0, and the re-pinned `json`, `encoding`, `time`, and, in `sigv4`, `collections` 0.1.4.1. Breaking: `Http`, `Hairpin`, `Json`, and sibling types come from the new versions.
- `camber` 0.15.0.0, `hairpin` 0.13.0.0: import `http` 0.38.0.0, `bytes` 0.3.3.0, `json` 0.7.0.0, `time` 0.3.0.0, and, in `camber`, `notch` 0.4.0.0 and `files` 0.3.0.0. Breaking: `Http`, `Json`, and sibling types come from the new versions.
- `http` 0.38.0.0, `postgres` 0.3.0.0, `redis` 0.3.0.0: import `bytes` 0.3.3.0 and `dns` 0.7.0.0, so a DNS name longer than 255 wire octets fails before a query is sent. `http` also imports `json` 0.7.0.0, `encoding` 0.5.0.0, `http2` 0.4.0.0, `time` 0.3.0.0, and `zlib` 0.4.0.0. Breaking: `Http.Body`, `Json.Val`, and sibling types come from the new versions.
- `archive` 0.5.0.0, `dns` 0.7.0.0, `stream` 0.3.0.0, `websocket` 0.4.0.0: import `bytes` 0.3.3.0 and the re-pinned `files`, `hash`, and `zlib`. `archive` drops its second `bytes` 0.3.2.0 import. Breaking: `Bytes` and sibling types come from the new versions.
- `cache` 0.3.0.0, `crdt` 0.2.0.0, `journal` 0.3.0.0, `notch` 0.4.0.0, `protobuf` 0.2.0.0, `regex` 0.8.0.0, `scheduler` 0.4.0.0, `zlib` 0.4.0.0: import `bytes` 0.3.3.0 and the re-pinned `cbor`, `collections` 0.1.4.1, `files`, `hash`, and `time`. Breaking: types from those siblings come from the new versions.
- `cbor` 0.3.0.0, `csv` 0.3.0.0, `files` 0.3.0.0, `hash` 0.3.0.0, `http2` 0.4.0.0, `migrate` 0.3.0.0, `multipart` 0.3.0.0, `process` 0.5.0.0, `property` 0.4.0.0, `tar` 0.3.0.0, `time` 0.3.0.0: import `bytes` 0.3.3.0, and `migrate` imports `json` 0.7.0.0 and `encoding` 0.5.0.0. Breaking: `Bytes` and `Json` types come from those versions.
- `collections` 0.1.4.1: `PROOF.bend` imports `lemmas` 0.1.1.0.
- `lemmas` 0.1.1.0 and `collections` 0.1.4.0: take Nat and Bool lemmas from `bend-mathlib@0.7.4.0`. Every proof in the kit now imports that one mathlib version.
- `llm` 0.12.0.0: `stream.close(c, s)` closes a stream through `Hairpin.stream.close` and returns the client, so a stream read to its end gives its connection back to the client's pool. The next `send` or `stream` to the same origin skips the TCP and TLS handshakes. Breaking: `stream.close` takes the client and returns it.
- `camber` 0.14.0.0, `jwt` 0.10.0.0, `oauth2` 0.10.0.0, and `sigv4` 0.10.0.0: import `http` 0.37.0.0 and, except `camber`, `hairpin` 0.12.0.0. Breaking: `Http` and `Hairpin` types come from those versions.
- `llm` 0.11.0.0 and `webhooks` 0.10.0.0: import `http` 0.37.0.0 and `hairpin` 0.12.0.0. Their judges return a `Hairpin.Verdict`: a failure that another try may clear is `VerdictAgain`, and any other result settles as `Hairpin.judge` settles it, so a 4xx is `VerdictCaller` and does not open the breaker. Breaking: `Llm.again` and `Llm.open.judge` return `Hairpin.Verdict`; `Webhooks.send.judge` returns `Hairpin.Verdict`, and `send.again` gives the old `Retry-After` hint.
- `hairpin` 0.12.0.0: imports `http` 0.37.0.0. `open.as` opens each stream on the client's pool, so a stream to an origin the client already reached skips the TCP and TLS handshakes. `stream.close(c, st)` closes a stream and gives its connection back to the pool when its body was read to its end. Breaking: `Http` types come from 0.37.0.0.
- `runner` 0.9.0.0: each target's breaker survives a restart. A `Break{target, state}` record (tag 10) is appended when an admit or an outcome changes a breaker, before the attempt it admits starts, and snapshots hold the breakers. `open` restores them, so an open breaker keeps its `until`, and a half-open breaker counts no probe in flight. `replay_live` and `replay_snapshot` cover `Break` through `step`. Breaking: `State` has a fourth field, `breakers`, `Runner` has no `breakers` field, and `Op` has `Break`; `max` must fit the largest `Break` record.
- `http` 0.37.0.0: streams reuse pooled connections. `pool.open`, `pool.open.with`, `pool.open.how`, and `pool.open.raw.how` open a stream on an idle socket to the origin when the pool has one, and `pool.stream.close` gives the socket back when the body was read to its end and decoded cleanly. A stream request now sends `Connection: keep-alive`, and a reused socket that fails before any response byte is retried once for an idempotent method. On a local keep-alive server, 200 small streams took 25.7 ms on a new connection each and 11.5 ms on one pool. Breaking: `stream.hops` takes and returns the pool; `stream.origin` and `stream.origin.choice` take the pool and return it; `Stream` has a `back` field; `stream.init.jar` is now `stream.init.pool`.
- `hairpin` 0.11.0.0: a judge returns a `Hairpin.Verdict` in place of a `Retry-After` hint. `Hairpin.outcome` gives `Retry.Failed` for a 4xx, a 5xx that is not transient, and an error that would repeat, such as DNS, so `runner` keeps such a job dead. The breaker counts a non-transient 5xx and such an error, but not a 4xx. `outcome_failed` and `breaker_counts` prove it. Breaking: `request.as` and `open.as` take a judge that returns `Result & Hairpin.Verdict`, and `Hairpin.outcome` takes a `Verdict`.
- `migrate` 0.2.0.0: records hold `plan` and the note as `Bytes`, and decode compares keys and names as packed words. Numbers are read from and written to digit bytes. The 20,000-record bench fell from 83.6 ms to 37.8 ms. Proved: decoding an encoded record of any version gives the record back, given that the decimal codec gives every `U32` back; and every key, period, and status name the encoder writes is the one the decoder finds. Breaking: `plan` is `Bytes.Bytes`; the v2 note is `Maybe<&1, Bytes.Bytes>`, so an absent note and an empty note differ; errors name a `Key`; a key from another version is `Unexpected{key}`, and `Unknown{key}` holds the key's bytes; records, `Terms`, `Dropped`, and `Error` are `Type`, so `Result` takes `&1`. It no longer imports `encoding`.
- `crdt` 0.1.0.0: new package. `GCounter` is a state-based grow-only counter on a dense list of `U32` counts, one for each replica index. `inc` and `value` return `None` instead of wrapping. `encode` and `decode` use a CBOR array; `decode` rejects a non-array, a non-`U32` item, a trailing 0, and more than `cap` replicas. Proved for every state: merge is commutative, associative, idempotent, and the least upper bound; an increment never lowers a count; merge and increment keep a state valid; two replicas that received the same states in any order, with duplicates, hold the same state; and the CBOR boundary admits only valid states and round-trips them.
- `migrate` 0.1.0.0: new package. One record family, subscriptions, in three JSON versions, with validated decode, explicit migrations between versions, and encode. Proved: each migration keeps the billing terms, a valid record of any version upgrades to a valid v3 record, decode returns only valid records, the v1-to-v3 chain equals the direct v1 meaning, v1 and v2 round-trip on the records v1 can hold, and v2 to v3 drops exactly the note.
- CI: Bend 2.0.38. `scripts/check.sh` reads the 2.0.38 verdict, which lists defs as `defs that depend on …: a, b` lines and a `Hint:` line. A law that relies on unsafe or foreign code still fails.
- `process` 0.4.0.1: the C and JS twins name constructors and effects with `CID(...)`. Under 2.0.38 the C runtime no longer defines `CID_SNIL`, `CID_CON`, and the like, and JS effect ids keep their `:`, so the old names failed to build or to register.
- `journal` and `websocket` proofs take `list.bend` from `bend-mathlib@0.7.4.0`. The 2.0.38 `List.all` stops at the first `False`, so `all_append` in 0.7.2.0 no longer checks.
- Examples and checks: `camber`'s examples, `authz/check.bend`, and `gateway`'s app, check, and demo import `camber` 0.13.0.0.
- `camber` 0.13.0.0: imports `notch` 0.3.0.0. Breaking: `Notices.Enabled` takes a `notch` 0.3.0.0 `Format`, such as `Notch.Logfmt{}`.
- `notch` 0.3.0.0, `websocket` 0.3.0.0, `multipart` 0.2.0.1: Base 2.0.38 declares `Event.Text`, and constructor names are global. Breaking: `Notch.Text` is now `Notch.Logfmt`, and `WS.Text` is now `WS.TextMessage`. The `multipart` rename is internal.
- CI: `scripts/check.sh` accepts the `bend X is available: run bend update` notice, so a local `bend` older than the latest release still passes.
- Examples: `runner/example.bend` imports `webhooks` 0.9.0.0 and `hairpin` 0.10.0.0. The kit now uses one version of `retry`, `hairpin`, and `webhooks`.
- `jwt` 0.9.0.0, `llm` 0.10.0.0, `oauth2` 0.9.0.0, `sigv4` 0.9.0.0, `webhooks` 0.9.0.0: import `hairpin` 0.10.0.0, and `llm`, `sigv4`, and `webhooks` import `retry` 0.2.0.0. `gateway`'s app, check, and demo import them too. Breaking: `Hairpin` and `Retry` types come from those versions.
- `runner` 0.8.0.0: imports `retry` 0.2.0.0. A `Retry.Failed` attempt gives `Abandon{id, WhyFailed}`, so its ticket is dead after one attempt, with its payload; the codec writes why 3. `failed_abandon` proves it. The webhook example answers `Failed` for a non-2xx status that will not change. Breaking: `Why` has `WhyFailed`, and outcomes are `retry` 0.2.0.0 types.
- `hairpin` 0.10.0.0: imports `retry` 0.2.0.0. It never answers `Retry.Failed`. Breaking: `Retry` types come from that version.
- `retry` 0.2.0.0: `Failed` is a failure that another try would repeat. `plan` stops on it, and `failed` counts it for the breaker. Breaking: `Settled` now means a success only, and a match on `Outcome` needs a `Failed` case.
- `runner` 0.7.0.0: other fibers enqueue and cancel while attempts run. `inbox` gives the runner's channel, and `ask.enqueue` and `ask.cancel` send an ask on it; `tick` appends and answers each ask as it reads attempt outcomes, so the owner stays the one writer. A `tick` whose fuel ends keeps the attempts that still run, and the next `tick` settles them. `drain` also waits for those attempts, and `close` closes the inbox. Breaking: `Runner` holds the inbox and the attempts that run.
- `commands` 0.1.0.0: new package. `handle` runs a command in one `BEGIN IMMEDIATE` SQLite transaction: it finds the record for the id, runs a pure `decide` on a new id, and commits the state, the record, and the outbox effects together. A duplicate replays the recorded outcome, and an id reused with another payload is a conflict. `prune` bounds the retention window. Proved over the pure `step`, for every domain: a duplicate writes nothing and replays the recorded outcome, a conflict writes nothing, an accepted command records exactly the result it replies, a refusal keeps the state, and a retry after the first commit replays it. `ledger.bend` is a webhook-fed payment ledger on `json` and `collections`; `check.bend` covers restarts, a crash before `COMMIT`, and duplicates delivered by two processes at once.
- `http` 0.36.0.0: `open` and `open.how` take the same proxy route as `fetch`: `http_proxy`, `https_proxy`, and `no_proxy` apply, an HTTP proxy gets an absolute-form target, and an HTTPS proxy gets `CONNECT` before TLS. `open.how` and `open.raw.how` take a CA file after `cert`, as `fetch.ca` does; it follows only same-origin hops, and `""` trusts the default store. Breaking: `open.how`, `open.raw.how`, and `open.how.enc` take `ca`; `StreamHops` has a `ca` field; `route.open` takes the h2 offer flag; `pool.origin.proxy` is now `origin.route` plus `pool.origin.route`.
- Examples and checks: `camber`'s examples, `authz/check.bend`, `gateway`'s app, check, and demo, and `runner/example.bend` import `camber` 0.11.0.0, `webhooks` 0.7.0.0, `hairpin` 0.8.0.0, `http` 0.35.0.0, and `json` 0.6.1.1. The kit now uses one version of each of those.
- `camber` 0.11.0.0, `jwt` 0.7.0.0, `llm` 0.8.0.0, `oauth2` 0.7.0.0, `sigv4` 0.7.0.0, `webhooks` 0.7.0.0: import `http` 0.35.0.0 and `json` 0.6.1.1, and all but `camber` import `hairpin` 0.8.0.0. Breaking: `Http`, `Hairpin`, and `Json` types come from those versions.
- CI: `scripts/pins.sh` fails on a `scripts/pins.allow` line that no import uses, and when a `VERSION` rises it lists the siblings still on the old version.
- CI: `scripts/pins.sh` fails a pull request whose changed packages import a sibling at a version other than its `VERSION`, or by hash; `scripts/pins.allow` lists the waves still waiting on a publish. `webhooks` builds natively, so two versions of one C effect cannot slip back in.
- `runner` 0.3.0.0: imports `scheduler` 0.3.0.0 and `collections` 0.1.3.0. Breaking: tickets are `scheduler` 0.3.0.0 types.
- `hairpin` 0.8.0.0: imports `http` 0.35.0.0 and `json` 0.6.1.1. Breaking: `Http` and `Json` types come from those versions.
- `http` 0.35.0.0: imports `json` 0.6.1.1. Breaking: `Http.json` and `post.json` take and give that version's `Json.Val`.
- `scheduler` 0.3.0.0: imports `collections` 0.1.3.0. Breaking: `State` holds a `collections` 0.1.3.0 `Heap`.
- `camber` 0.10.0.0, `jwt` 0.6.0.0, `llm` 0.7.0.0, `oauth2` 0.6.0.0, `sigv4` 0.6.0.0, `webhooks` 0.6.0.0: import `http` 0.34.0.0, and all but `camber` import `hairpin` 0.7.0.0, so `Hairpin.open.as` honors the client's redirect mode, jar, and certificate, and a program with `hairpin` 0.7.0.0 carries one version of the `http` C effects. Breaking: `Http` and `Hairpin` types come from those versions.
- `gateway` 0.2.0.0: imports `cache` 0.2.0.0 and `collections` 0.1.3.0. Its one-key cache proofs use the published `order_string_refl` in place of a local proof about `key.cmp`. Breaking: `Gate` holds a `cache` 0.2.0.0 `Cache`.
- `cache` 0.2.0.0, `sigv4` 0.5.0.1: order `String` keys with `Order.string` from `bend-kit-collections@0.1.3.0`. `cache` proves that `start`, `complete`, `invalidate`, and `evict` on one key leave every other key's slot as it was, and that every operation keeps the slots a search tree. Breaking for `cache`: `key.cmp` is gone, and `Cache` holds a `collections` 0.1.3.0 `OMap`.
- `collections` 0.1.3.0: `order.bend` adds `Order.string`, a code-point order on strings that does not rebuild them. Proved: it is reflexive, antisymmetric, transitive, and EQ means equal strings, so it meets the `OMap` laws. `LAWS.bend` and `PROOF.bend` now publish with the package, so dependent packages can cite the `OMap` and `Order` laws.
- `hairpin` 0.7.0.0: `open.as` follows the client's redirect mode, presents its certificate, and sends and stores cookies through its jar, as `request.as` does. The client's jar comes back with the stream's `Set-Cookie` fields. Breaking: imports `http` 0.34.0.0, so `Http` types come from that version.
- `gateway` 0.1.0.0: new package. One gate composes `authz`, `resources`, and `cache`: authorize, take one unit, read the cache, and on a miss start a fetch that `finish` completes and gives back. Proved: a denied request reserves nothing and starts no fetch; a full pool answers Busy and changes nothing; hits, misses, and every upstream result (found, missing, failure, open breaker) give back exactly the unit they took; and an older fetch that answers late does not change the cache. `app.bend` is a Camber app with one guarded route that fetches through `hairpin` with a retry budget and a circuit breaker.
- `http` 0.34.0.0: `open.how(mode, cert, jar, method, url, headers, body, ms)` and `open.raw.how` open a stream with the redirect mode, client certificate, and cookie jar of `fetch`, and return the jar beside the stream. They reuse `fetch`'s redirect policy and jar logic. `ModeError` fails on a redirect, `ModeManual` returns the redirect as the stream, the certificate follows only same-origin hops, and each hop sends and stores cookies. `open`, `open.with`, `open.raw`, and `open.raw.with` keep following redirects with no certificate and no jar. Breaking: `stream.hops` takes the mode and a `StreamHops` state and returns the jar beside the stream; `open.with.enc` is now `open.how.enc`.
- `camber` 0.9.0.0: the owner keeps lent resources in a `bend-kit-resources@0.1.0.0` pool. `Counts.in_use` is the pool's reserved count. A `Returned` with no matching `Submit` stops the owner instead of clamping `in_use` at zero. Breaking: `OwnerStep` carries a `Ledger`, not `Counts`.
- `jwt` 0.5.0.0, `llm` 0.6.0.0, `oauth2` 0.5.0.0, `sigv4` 0.5.0.0, `webhooks` 0.5.0.0: import `hairpin` 0.6.0.0, `http` 0.33.0.0, and the converged siblings by name. Programs that use them now carry one version of each C effect, so they build natively. Breaking: `Hairpin`, `Http`, `Time`, `Json`, and `Bytes` types come from those versions.
- `camber` 0.8.0.0, `hairpin` 0.6.0.0: import `http` 0.33.0.0 and the converged siblings by name. `hairpin` imports one `time` (0.2.0.0) for both wall and monotonic clocks, so it no longer pulls two versions of the `time` C effect into one program. Breaking: `Http`, `Time`, `Json`, and `Bytes` types come from the converged versions.
- `archive` 0.3.0.0, `http` 0.33.0.0, `runner` 0.2.0.0: import the converged siblings by name. `http` takes `bytes` 0.3.2.0, `json` 0.6.0.0, `encoding` 0.4.0.0, `http2` 0.3.0.0, `zlib` 0.3.0.0, `url` 0.4.1.0, and `time` 0.2.0.0. Breaking: `Http` `Instant`s are `time` 0.2.0.0 values, and `Bytes` is the 0.3.2.0 type.
- `journal` 0.2.0.0, `notch` 0.2.0.0, `stream` 0.2.0.0, `zlib` 0.3.0.0: import the converged siblings by name: `bytes` 0.3.2.0, `hash` 0.2.0.0, `files` 0.2.0.0, and `time` 0.2.0.0. Breaking: `Bytes`, `Instant`, and `files` types in their APIs come from those versions.
- `cbor` 0.2.0.0, `csv` 0.2.0.0, `encoding` 0.4.0.0, `files` 0.2.0.0, `hash` 0.2.0.0, `http2` 0.3.0.0, `json` 0.6.0.0, `multipart` 0.2.0.0, `process` 0.3.0.0, `property` 0.3.0.0, `regex` 0.7.0.0, `time` 0.2.0.0, `postgres` 0.2.0.0, `redis` 0.2.0.0: import `bend-kit-bytes@0.3.2.0` by name, in place of the 0.3.0.0 hash pin or 0.3.1.0. `regex` imports `bend-kit-unicode@0.1.0.0` by name. Breaking: `Bytes` in their APIs is the 0.3.2.0 type. Their READMEs are checked against the code.
- `runner` 0.1.0.0: new package. A durable job runner from `journal`, `scheduler`, `resources`, and `retry`. Each queue transition is one fsync'd journal record, and `open` replays them, then requeues the tickets that a crash left running. A `resources` pool bounds the attempts that run at once; failed attempts requeue at retry's wait, and a breaker per target defers new attempts while it is open. Proved: replay of any committed prefix equals the live state, a completed or cancelled ticket is never selected again (after recovery too), each attempt holds one pool unit and gives it back once, and a requeue waits retry's wait. `example.bend` is a webhook outbox through `webhooks` and `hairpin`.
- `llm` 0.5.0.0: `stream` opens through `Hairpin.open.as`, so a stream open shares the retry budget, backoff, and circuit breaker that `send` uses. Its own retry loop is gone. Breaking: imports `hairpin` 0.5.1.0, so `Hairpin` types come from that version, and a denied stream open is `ErrNet{ErrDenied{...}}`.
- `hairpin` 0.5.1.0: `open.as` opens a streamed response under the same budget, deadline, backoff, and circuit breaker as `request.as`. A refused stream closes when the next attempt is admitted; the last one comes back open.
- `hairpin` 0.5.0.0: reads the monotonic clock with `Time.mono.ms` from `bend-kit-time@0.1.3.0`. Breaking: `Hairpin.now.ms` is gone; call `Time.mono.ms()` from that version. `Http` `Instant`s still come from `time` 0.1.2.1.
- `scheduler` 0.2.0.0: `live.bend` and the benchmark read `Time.mono.ms` and `Time.mono.us` from `bend-kit-time@0.1.3.0`. Breaking: `clock.bend` (`Clock.now`, `Clock.now_us`, `Clock.micros`) is gone.
- `llm`, `webhooks`, `sigv4`, `jwt`, and `oauth2` 0.4.0.0: import `hairpin` 0.4.0.0, and `llm`, `webhooks`, and `sigv4` import `Retry` from `bend-kit-retry@0.1.0.0`. Breaking: `Hairpin` and `Retry` types come from those versions, so a `bend-kit-retry` budget passes straight to `Webhooks.send.in`.
- `time` 0.1.3.0: `mono.ms` and `mono.us` read the monotonic clock as a `Nat` of milliseconds or microseconds, through the pure `Duration.to_ms_nat` and `Duration.to_us_nat`.
- `hairpin` 0.4.0.0: imports the retry policy from `bend-kit-retry@0.1.0.0`. Breaking: `bend-kit-hairpin@0.4.0.0/retry.bend` is gone; import `bend-kit-retry@0.1.0.0/retry.bend`, and `Retry` types come from that package. The retry laws and proofs moved there too.
- `retry` 0.1.0.0: new package. Hairpin's retry policy (attempt budget, deadline, backoff, circuit breaker) and its proofs, with no HTTP imports.
- `cache` 0.1.0.0: cache validity for keyed values. Fetches take per-key generations; a completion lands only at or above the key's floor, then raises it. Invalidation voids fetches in flight, eviction keeps generations, and entries expire by TTL or negative TTL from the fetch start. Proved over any sequence of operations on a key: no expired read, stale completions stay stale, an older fetch cannot overwrite a newer one, and eviction changes only the current entry.
- `authz` 0.1.0.0: new package. Pure authorization policies with deny-overrides, default deny, intersection, and fail-closed missing context, with proved composition laws. `check.bend` guards a Camber route with it.
- `journal` 0.1.0.0: an append-only journal. Each record is one frame with a checked length and a CRC-32. Appends are fsync'd before they answer. `open` cuts a torn tail and refuses a corrupt frame. Proved on a list model: round trip, exact committed prefix after a torn append, corruption that a later tail cannot hide, order kept with nothing invented, and replay equal to a fold over the recovered records.
- `jwt`, `webhooks`, `oauth2`, and `sigv4` 0.3.0.1: import `crypto` 0.2.2.1, so native builds on Bend 2.0.36 compile.
- `llm`, `webhooks`, `sigv4`, `jwt`, and `oauth2` 0.3.0.0: import `hairpin` 0.3.0.0, `bend-kit-http@0.32.0.0`, and `time` 0.1.2.1, so they check on Bend 2.0.36. Breaking: `Http` and `Time` types come from those versions. The local test servers in `check.bend` use the current `Http.conn`.
- `hairpin` 0.3.0.0: imports `bend-kit-http@0.32.0.0` instead of `0.23.0.1`, and `time` 0.1.2.1, so it checks on Bend 2.0.36. Breaking: `Http` and `Time` types come from those versions.
- `scheduler` 0.1.0.0: pure deadline/FIFO queues, one-shot running tokens and cancellation, and fixed-rate/fixed-delay recurrence with Skip and bounded CatchUp, quantified proofs, a monotonic worker consumer, and standard-library benchmarks.
- `multipart` 0.1.1.1: imports `crypto` 0.2.2.1, so native builds on Bend 2.0.36 compile.
- CI runs Bend 2.0.36.
- `camber` 0.7.0.0: imports `bend-kit-http@0.32.0.0` and requires Bend 2.0.36. `submit` answers the `Chan.send` result, so a failed submit gives back its message. A resource that cannot return to its owner goes to `destroy`. It imports `time` 0.1.2.1, `wire` 0.4.6.1, `files` 0.1.1.1, and `notch` 0.1.0.1, so `Time` and `Wire` match `http` 0.32.0.0 and native builds compile.
- `http` 0.32.0.0: imports `bend-kit-http2@0.2.0.0` and `bend-kit-concurrency@0.2.0.0`, and requires Bend 2.0.36 for the `Result` from `Chan.send`. It imports the effect packages fixed for Bend 2.0.36 (`wire` 0.4.6.1, `dns` 0.6.0.2, `time` 0.1.2.1, `zlib` 0.2.0.1), so native builds compile.
- `multipart` 0.1.1.0: the decoder step `Wait` is now `Pause`, because Base 2.0.36 declares `Wait`.
- `concurrency` 0.2.0.0: requires Bend 2.0.36, where `Chan.send` answers `Result<&1, &1, A, Unit>`. A relay keeps the unsent value in `RSent` instead of a `Bool`.
- `http2` 0.2.0.0: the `Reply` constructor `Ready` is now `Advanced`, because Base 2.0.36 declares `Ready`.
- `postgres` 0.1.0.2 and `redis` 0.1.0.2: import `wire` 0.4.6.1, `dns` 0.6.0.2, and (postgres) `crypto` 0.2.2.1, so native builds on Bend 2.0.36 compile.
- `dns` 0.6.0.2, `archive` 0.2.0.1, `notch` 0.1.0.1, `stream` 0.1.0.1, and `websocket` 0.2.0.1: import the effect packages fixed for Bend 2.0.36 (`wire` 0.4.6.1, `zlib` 0.2.0.1, `time` 0.1.2.1, `files` 0.1.1.1, `crypto` 0.2.2.1), so native builds compile.
- `property` 0.2.0.0: imports `random` 0.1.0.1, so native builds compile. Breaking: `Rand.Rng` comes from that version.
- `llm` 0.2.0.0: `send` retries through `Hairpin.request.as` with llm's own judge (408, 409, 429, 5xx), on one budget per call, instead of its own loop. Breaking: `ErrNet` holds a `Hairpin.Err`.
- `webhooks` 0.2.0.0: `send` retries through `Hairpin.request.as` instead of its own loop. `send.in` delivers inside a caller's retry layer on a shared `Retry.Budget`. Breaking: `SendNet` holds a `Hairpin.Err`. The delivery smoke moved into `check.bend`.
- `sigv4` 0.2.0.0: requests go through `Hairpin.request.as` with `Accept-Encoding: identity`, not Hairpin's internals. Breaking: `ErrNet` holds a `Hairpin.Err`.
- `jwt` 0.2.0.0, `oauth2` 0.2.0.0: on `hairpin` 0.2.1.0. Breaking: `Net` and `ErrNet` hold a `Hairpin.Err`.
- `hairpin` 0.2.1.0: `Hairpin.request.as` takes the retry judge, the idempotency, and the `Accept-Encoding` value from the caller, so an API with its own retry rules keeps the shared budget, deadline, backoff, and breaker. `Hairpin.budget(c)` gives the budget of one plain request.
- `hairpin` 0.2.0.0: a proven retry policy in `retry.bend`: a shared attempt budget across nested layers (`Hairpin.request.in`), operation deadlines (`Hairpin.deadline`), bounded jittered backoff, and a circuit breaker (`Hairpin.circuit`). Breaking: results are `Result<Hairpin.Err, Http.Res>`, where `ErrDenied` says why no attempt started.
- `resources` 0.1.0.0: bounded capacity pools with affine reservations. Reserve, release, split, and combine, with proved conservation laws.
- `http` 0.31.1.1: admission imports `bend-kit-resources@0.1.0.0` from the hub, not a bundled copy.
- `http` 0.31.1.0: admission keeps its connection, active, and buffered counts in `resources` pools. A give with no matching take stops the server instead of wrapping a counter.
- `websocket` 0.2.0.0: frame decoding is `next`, proved on a list model: read boundaries do not change frames, rest, or faults, decoded frames and faults stay fixed, every frame consumes input, payloads obey max, and pending input is bounded. `parse` takes a `Bytes.Cursor` and `push` appends reads, so a frame no longer copies the rest of its read; `Conn.input` is a `Bytes.Cursor`. A 64-bit length of 2^32 or more is rejected even with the largest max.
- `crypto` 0.2.2.1, `dns` 0.6.0.1, `files` 0.1.1.1, `random` 0.1.0.1, `sqlite` 0.1.0.1, `tty` 0.1.0.1, `wire` 0.4.6.1, `zlib` 0.2.0.1, and `time` 0.1.2.1: register C effects with the two-argument `io_eff` of Bend 2.0.36, so native builds that use these packages compile.
- `process` 0.2.0.1: register C effects with the two-argument `io_eff` of Bend 2.0.36 and name them with `CID(...)`. Before, `wait` registered under the runtime's own `CID_WAIT`, so a native `wait` call failed with "an alien request".
- `protobuf` 0.1.0.0: bounded pure proto3 wire codec and a standard `protoc` plugin for typed Bend messages, with unknown fields and published Bytes/F64 types.
- `f64` 0.1.0.0: IEEE 754 binary64 add, subtract, multiply, and divide. Soft-float until Base has `F64`.
- Apache-2.0 license, contributor guide, security policy, and issue templates.
- Local HTTP smokes fail CI. A live fetch failure does not.
