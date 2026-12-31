# bend-kit

Packages for Bend 2 that Base does not include. Each package has its own laws and its own hub version. Networking came first, so `http` and the packages under it are the most complete. [ROADMAP.md](ROADMAP.md) is the backlog.

Browse the [website](https://bend-kit.paymahn.workers.dev/) for package documentation and the Markdown playground.

This project was called bend-net. The old hub names, `bend-net-*`, still resolve. They get no new versions.

Licensed under Apache-2.0. See [LICENSE](LICENSE). [Contributing](CONTRIBUTING.md). [Security](SECURITY.md).

[![ci](https://github.com/paymog/bend-kit/actions/workflows/ci.yml/badge.svg)](https://github.com/paymog/bend-kit/actions/workflows/ci.yml)

## Install

You need [Bend 2.0.38 or newer](https://bend-lang.com/install.sh) and [Bun 1.4.2](https://bun.sh/docs/installation). macOS or Linux, including WSL. Windows is not supported.

`lemmas` and `runner` need Bend 2.0.40 or older. They import `bend-mathlib`, which does not check with Bend 2.0.41 ([bendlang/bend#2427](https://github.com/bendlang/bend/pull/2427) is the fix).

```bend
import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes

def show(r: Bytes.Bytes & U32) -> IO(Unit):
  (b, n) = r
  IO.print(U32.show(n) ++ " " ++ Bytes.to_string(b))

def main() -> IO(Unit):
  show(Bytes.length(Bytes.from_string("hi")))
```

`bend` fetches that import and checks it against the published hash. A name and its hash are the same package. A different version is a different type.

The kit is in alpha. Types, names, and entry points can change. There is no compatibility shim. A break raises the second number of `VERSION`, from `0.3.0.0` to `0.4.0.0`, and the packages that import it move with it.

HTTP models come from `pure.bend`; client and server effects come from `http.bend`. HTTP model clocks use Time's `pure.bend` types. Read them with `Http.clock.now` or `Http.clock.mono`, not the distinct runtime clock types in `time.bend`.

## Proofs

Each package has `LAWS.bend` and `PROOF.bend`. In that folder, `bend PROOF.bend` prints `All terms check.` when every law holds. Proofs do not cover `.c` and `.js` effects. Those effects run host code.

## Same type

Import the version the callee imports when you pass it a value. The newest folder version is often a different type. Each package README names the pins in its entry file.

This section comes from entry-file imports and package versions. Run `scripts/repin.py --guidance` to update it without hub access.

`http@0.50.7.0` imports: `bytes@0.4.6.0`, `concurrency@0.2.0.0`, `dns@0.9.4.0`, `http2@0.7.4.0`, `json@0.9.5.0`, `time@0.6.4.0`, `url@0.4.3.0`, `wire@0.4.10.0`, `zlib@0.8.5.0`.

| Dependency pin | Consumers |
|---|---|
| `bend-kit-http@0.50.4.0` | `jwt@0.23.3.0`, `llm@0.23.3.0`, `oauth2@0.23.0.0`, `sigv4@0.22.1.0`, `webhooks@0.21.3.0` |
| `bend-kit-http@0.50.7.0` | `camber@0.24.1.0`, `hairpin@0.23.4.0` |
| `bend-kit-hairpin@0.23.3.0` | `jwt@0.23.3.0`, `llm@0.23.3.0`, `oauth2@0.23.0.0`, `sigv4@0.22.1.0`, `webhooks@0.21.3.0` |

## Native libraries

The effects load these libraries at run time. Set the override when the library is not on the default search path. On macOS, `brew install openssl@3` covers TLS and crypto.

| Library | Used by | Override |
|---|---|---|
| OpenSSL 3 `libssl` | `wire` TLS, HTTPS in `http` and `hairpin` | `BEND_LIBSSL` |
| OpenSSL 3 `libcrypto` | `crypto`, and signing through it | `BEND_LIBCRYPTO` |
| `libsecp256k1` | `secp256k1` | `BEND_LIBSECP256K1` |
| `libsqlite3` | `sqlite` | `BEND_LIBSQLITE` |
| `libz` | `zlib` inflate and gzip, `archive` DEFLATE, `http` gzip | `BEND_LIBZ` |
| `libzstd` | `zlib` and `http` zstd | `BEND_LIBZSTD` |
| `libbrotlidec` | `zlib` and `http` brotli | `BEND_LIBBROTLIDEC` |

`files`, `process`, `dns`, `time`, `random`, and `tty` call the OS through effects. They do not load one of those libraries. Proofs do not cover any of these effects.

## Calling the packages

A `Socket`, `File`, `Cursor`, or `Client` is used once. The call returns the handle beside the result. Pass that handle on.

Octet buffers are `Bytes`: four octets in each `U32`. Use `String` for short text, such as header fields, paths, URLs, and code points.

`match` takes a parameter, not a computed value. Match a `Result` in a helper.

A body over about 30 KB overflows `bend file.bend`. Build it with `bend file.bend -o app`.

Each package README has the import, one example, and the limits that change the call. `bench/README.md` records timings. Benchmark runners reject missing results or checksum changes in any measured repetition. CI does not run benches.

## Packages

### Bytes and text

| Package | Import | What it does |
|---|---|---|
| [`bytes`](bytes) | `bend-kit-bytes@0.4.6.0/bytes.bend` | Packed byte buffers, cursors, endian integers, search, hex, base64, and decimal U32. |
| [`bits`](bits) | `bend-kit-bits@0.5.4.0/bits.bend` | Bit readers and writers over `Bytes`, LSB-first or MSB-first, and canonical Huffman codes and decode tables. |
| [`encoding`](encoding) | `bend-kit-encoding@0.6.5.0/encoding.bend` | UTF-8 between `String` and `Bytes`. |
| [`bech32`](bech32) | `bend-kit-bech32@0.2.0.0/bech32.bend` | Bech32 and Bech32m strings, with proven round trip and canonical decode. |
| [`base58`](base58) | `bend-kit-base58@0.3.4.0/base58.bend` | Base58 with the Bitcoin alphabet, with proven round trip and canonical decode. |
| [`unicode`](unicode) | `bend-kit-unicode@0.1.1.0/unicode.bend` | Unicode 17.0 category, NFC/NFD/NFKD, case folding, and grapheme clusters. |
| [`regex`](regex) | `bend-kit-regex@0.12.5.0/regex.bend` | Linear-time RE2 matching, with capture groups and `(?i)`. |
| [`parse`](parse) | `bend-kit-parse@0.2.1.0/parse.bend` | Parser combinators over text. `parse/json.bend` is a JSON grammar on them, not the `json` package. |
| [`fmt`](fmt) | `bend-kit-fmt@0.1.1.0/fmt.bend` | A string builder, `{}` formatting, padding, and shortest `F32` text. |
| [`text`](text) | `bend-kit-text@0.3.4.0/text.bend` | Myers diff with unified output, Levenshtein distance, and word wrap by display width. |
| [`template`](template) | `bend-kit-template@0.5.4.0/template.bend` | Mustache templates: variables, sections, inverted sections, comments, partials, and set delimiters, HTML-escaped by default. |
| [`markdown`](markdown) | `bend-kit-markdown@0.3.15.0/markdown.bend` | CommonMark 0.31.2 to HTML, with opt-in GitHub extensions. All 652 spec examples pass. |
| [`int`](int) | `bend-kit-int@0.3.3.0/int.bend` | `U8`, `U16`, `U64`, `I32`, and `I64`. `U64` and `I64` are two `U32` halves. |
| [`hash`](hash) | `bend-kit-hash@0.4.6.0/hash.bend` | FNV-1a, xxHash, SipHash-1-3 and SipHash-2-4, CRC-32, and Adler-32. Not cryptographic. |

### Numbers and data

| Package | Import | What it does |
|---|---|---|
| [`f64`](f64) | `bend-kit-f64@0.1.6.0/f64.bend` | IEEE 754 binary64 arithmetic, square root, integer conversion, and shortest decimal text. Soft-float on two `U32` halves. |
| [`f32array`](f32array) | `bend-kit-f32array@0.3.4.0/f32array.bend` | Packed `F32` arrays: get, set, slice, map, fold, zip, pairwise and compensated dot and sum, max, and little- or big-endian `Bytes` and files. |
| [`bignum`](bignum) | `bend-kit-bignum@0.1.2.0/bigint.bend` | Exact integers, decimals, and rationals. Import `decimal.bend` or `rational.bend` for those types. |
| [`stats`](stats) | `bend-kit-stats@0.1.10.0/stats.bend` | Mean, variance, standard deviation, quantiles, a histogram, and linear regression over `F64` lists, plus `U32` gcd, lcm, and integer square root. |
| [`json`](json) | `bend-kit-json@0.9.5.0/json.bend` | JSON values as RFC 8259, over `Bytes`. |
| [`csv`](csv) | `bend-kit-csv@0.4.4.0/csv.bend` | RFC 4180 records over `Bytes`. |
| [`cbor`](cbor) | `bend-kit-cbor@0.5.4.0/cbor.bend` | RFC 8949 encode and decode over `Bytes`. |
| [`protobuf`](protobuf) | `bend-kit-protobuf@0.5.4.0/protobuf.bend` | Pure bounded proto3 messages over `Bytes`, with typed `protoc` code generation. |
| [`migrate`](migrate) | `bend-kit-migrate@0.6.3.0/migrate.bend` | Versioned subscription records over `Bytes`: validated JSON decode, proved migrations that keep their billing meaning, and a proved wire round trip for representable records. |
| [`tar`](tar) | `bend-kit-tar@0.4.4.0/tar.bend` | POSIX ustar and PAX archives over `Bytes`. |
| [`archive`](archive) | `bend-kit-archive@0.9.4.0/archive.bend`, `read.bend` | ZIP headers and CRC-32 checks. Read stored and DEFLATE entries. |
| [`zlib`](zlib) | `bend-kit-zlib@0.8.5.0/zlib.bend` | Pure DEFLATE, gzip, and zlib over `Bytes`; `native.bend` provides native gzip, zstd, and brotli. |
| [`crdt`](crdt) | `bend-kit-crdt@0.3.4.0/crdt.bend` | Grow-only counters with dense or sparse IDs, and a positive-negative counter. Proved merge, convergence, increment, and overflow laws. CBOR wire forms. |

### Network

| Package | Import | What it does |
|---|---|---|
| [`url`](url) | `bend-kit-url@0.4.3.0/url.bend` | RFC 3986 parse, print, resolve, and percent-encoding. |
| [`netip`](netip) | `bend-kit-netip@0.1.2.0/netip.bend` | IPv4, IPv6, and CIDR values. No DNS. |
| [`dns`](dns) | `bend-kit-dns@0.9.4.0/dns.bend` | DNS codec and host lookup. |
| [`wire`](wire) | `bend-kit-wire@0.4.10.0/wire.bend` | TCP, UDP, and TLS sockets. |
| [`http`](http) | `bend-kit-http@0.50.7.0/http.bend` | HTTP/1.1 and HTTP/2 client, and an HTTP/1.1 server. |
| [`http2`](http2) | `bend-kit-http2@0.7.4.0/http2.bend` | RFC 9113 frames and an incremental HTTP/2 client. HPACK is `hpack.bend`. |
| [`hairpin`](hairpin) | `bend-kit-hairpin@0.23.4.0/hairpin.bend` | An HTTP client: base URL, headers, pool, cookies, redirects, streams, and proven retries with a shared budget, deadlines, and a circuit breaker. |
| [`retry`](retry) | `bend-kit-retry@0.3.0.0/retry.bend` | A pure retry policy: a shared attempt budget, a deadline, bounded backoff with jitter, and a circuit breaker, with proofs. |
| [`websocket`](websocket) | `bend-kit-websocket@0.6.5.0/websocket.bend` | RFC 6455 client handshake and frames. |
| [`multipart`](multipart) | `bend-kit-multipart@0.5.6.0/multipart.bend` | RFC 7578 form-data encode and decode. |

### Identity

| Package | Import | What it does |
|---|---|---|
| [`crypto`](crypto) | `bend-kit-crypto@0.2.5.0/crypto.bend` | Digests (including RIPEMD-160 and HASH160), HMAC, HKDF, AEAD, scrypt, RSA, and P-256 through OpenSSL 3. |
| [`secp256k1`](secp256k1) | `bend-kit-secp256k1@0.1.1.0/secp256k1.bend` | ECDSA, BIP340 Schnorr, and BIP32/BIP341 key tweaks on secp256k1 through libsecp256k1. |
| [`oauth2`](oauth2) | `bend-kit-oauth2@0.23.0.0/oauth2.bend` | Client credentials, refresh, and authorization code with PKCE. |
| [`authz`](authz) | `bend-kit-authz@0.1.0.0/authz.bend` | Pure authorization policies: deny-overrides, default deny, intersection, and fail-closed missing context. |
| [`jwt`](jwt) | `bend-kit-jwt@0.23.3.0/jwt.bend` | HS256/384/512, RS256, and ES256, plus JWKS lookup. |
| [`sigv4`](sigv4) | `bend-kit-sigv4@0.22.1.0/sigv4.bend` | AWS Signature V4 and S3 over `hairpin`. |
| [`webhooks`](webhooks) | `bend-kit-webhooks@0.21.3.0/webhooks.bend` | Standard Webhooks, Stripe, and GitHub signature checks. |

### Programs

| Package | Import | What it does |
|---|---|---|
| [`files`](files) | `bend-kit-files@0.6.5.0/files.bend` | POSIX path helpers in `pure.bend`, plus directory and packed file IO in `files.bend`. |
| [`storage`](storage) | `bend-kit-storage@0.19.3.0/storage.bend` | A SHA-256 content-addressed store for artifact trees, with proved sync plans, HTTP sync, ingress checks, and reachability collection. |
| [`stream`](stream) | `bend-kit-stream@0.6.4.0/stream.bend` | Bounded copies between files and TCP/TLS sockets. |
| [`process`](process) | `bend-kit-process@0.8.5.0/process.bend` | Commands with a child working directory and byte-exact stdin, stdout, and stderr. |
| [`collections`](collections) | `bend-kit-collections@0.4.2.0/omap.bend` | Ordered maps, a hash map, a vector, a deque, a heap, and comparators. Import the file you need. |
| [`time`](time) | `bend-kit-time@0.6.4.0/time.bend` | Clocks, dates, RFC 3339, HTTP-date, and TZif zones. |
| [`random`](random) | `bend-kit-random@0.2.0.0/random.bend` | Seeded xoshiro128**. Not for cryptography. |
| [`concurrency`](concurrency) | `bend-kit-concurrency@0.2.0.0/concurrency.bend` | Parallel map and reduce, a worker pool, `select`, and `timeout`. |
| [`scheduler`](scheduler) | `bend-kit-scheduler@0.8.2.0/queue.bend` | Pure deadline queues with proved due selection and ticket accounting, cancellation tokens, and bounded recurrence planning. |
| [`resources`](resources) | `bend-kit-resources@0.1.0.1/resources.bend` | Bounded capacity pools with affine reservations and proved accounting across operation traces. |
| [`journal`](journal) | `bend-kit-journal@0.5.4.0/journal.bend` | An append-only journal: checksummed frames, fsync'd appends, and proven crash recovery of the committed prefix. |
| [`runner`](runner) | `bend-kit-runner@0.26.1.0/runner.bend` | A durable job runner: a journaled queue, a bounded pool, retry with dead tickets, a breaker per target, and an inbox for other fibers, with proven replay and journal compaction. Successful replay of arbitrary mixed snapshot and operation bytes preserves both trie invariants before and after recovery resets probes, without a payload round-trip assumption. A failed decode cannot yield a successful recovered state. Accepted snapshots have ordered pending heaps with exact cached sizes, unique queue ids, disjoint live/dead identities, matching dead lookup keys, a fresh next id, and valid retry maps with exactly one entry per live ticket. Orphan recovery preserves freshness and establishes the accounting proof's id conditions. |
| [`planner`](planner) | `bend-kit-planner@0.9.3.0/pure.bend` | Dependency plans with proved order, closure, completeness, true errors, minimal invalidation, and safe reuse. Import `planner.bend` for the parallel build runner. |
| [`commands`](commands) | `bend-kit-commands@0.8.4.0/commands.bend` | Retry-safe commands: deduplication by id, recorded replies, and keyed rows, record, and outbox committed in one SQLite transaction, with proofs. |
| [`cache`](cache) | `bend-kit-cache@0.5.2.0/cache.bend` | Cache validity: expiry, negative results, invalidation, and generation-safe fetch completion. |
| [`notch`](notch) | `bend-kit-notch@0.8.4.0/notch.bend` | Leveled logfmt or JSON-lines logging. |
| [`tty`](tty) | `bend-kit-tty@0.2.1.0/tty.bend` | Terminal display width and ANSI styling. Terminal detection and size are in `os.bend`. |
| [`router`](router) | `bend-kit-router@0.3.2.0/router.bend` | Prepared HTTP routes. Target parsing is `target.bend`. |
| [`property`](property) | `bend-kit-property@0.5.4.0/property.bend` | Seeded generators, shrinking, and a property runner. |
| [`lemmas`](lemmas) | `bend-kit-lemmas@0.1.5.1/lemmas.bend` | Proved laws that relate `Word` and `U32` arithmetic to `Nat`, on top of `bend-mathlib`. |

### Services

| Package | Import | What it does |
|---|---|---|
| [`sqlite`](sqlite) | `bend-kit-sqlite@0.1.1.1/sqlite.bend` | Prepared statements through libsqlite3. |
| [`postgres`](postgres) | `bend-kit-postgres@0.5.5.0/postgres.bend` | Postgres protocol 3.0, SCRAM-SHA-256, and a pool. |
| [`redis`](redis) | `bend-kit-redis@0.6.4.0/redis.bend` | Redis and Valkey over RESP3, with pipelining and a pool. |
| [`llm`](llm) | `bend-kit-llm@0.23.3.0/llm.bend` | Anthropic, OpenAI, and DeepSeek, including SSE. |

### Applications

| Package | Import | What it does |
|---|---|---|
| [`camber`](camber) | `bend-kit-camber@0.24.1.0/camber.bend` | Prepared HTTP applications, typed inputs, and bounded dependency owners. |
| [`gateway`](gateway) | `bend-kit-gateway@0.7.1.0/gateway.bend` | A guarded read-through gateway: authorize, admit, serve from cache, and fetch on a miss, with proofs that every path gives its unit back. `app.bend` is the Camber app. |

For TOML 1.0, use [Emerging-Patterns/eztoml](https://github.com/Emerging-Patterns/eztoml) (`0xd79254973edee82bcf56616220876efe/main.bend`, v0.5.0). For CLI arguments, use [shake](https://github.com/Emerging-Patterns/shake).

## Layout

Each package is one folder. The folder name is the package name.

```
<package>/
  <package>.bend   entry file; its first comment line is the hub description
  publish.bend     optional publication entry; includes extra modules, such as proofs
  VERSION          the hub version; CI publishes it on merge to main
  LAWS.bend        the claims
  PROOF.bend       a proof of each claim
  check.bend       native examples, when the package has them
  fixtures.bend    fixed inputs with reference outputs, run by check.bend
  effs/            .c and .js effects, when the package has them
  bench/           timings, run by hand
```

`scripts/publish.sh` uses `publish.bend` when present, otherwise `<package>.bend`. Its first line must match `<package>.bend`, so the hub description and source link stay the same. `--check` checks the optional entry and compares every published file with the hub. Consumers still import the runtime entry.

`http/smoke.bend` does live fetches. `llm/smoke.bend`, `postgres/smoke.bend`, and `redis/smoke.bend` talk to a live service when their keys or server are set.

## Checks

For fast local feedback, run `scripts/check-cached.sh zlib/PROOF.bend` or pass a single proof file. The first run downloads and verifies the pinned Bend sources. Each entry file gets its own [bend-cache](https://github.com/bendlang/bend/tree/v2.0.40/tools/bend-cache) traces under `${XDG_CACHE_HOME:-$HOME/.cache}/bend-kit/traces`. Worktrees share traces for the same repository-relative path. The command needs Bun, `flock`, `timeout`, `curl`, `shasum`, and `tar`.

Use the uncached checks below before you push. Cached checks do not run fixtures or replace `bend <file.bend> --verdict`.

CI previews `zlib`, `tar`, and `f64` proofs with traces from GitHub Actions. A preview can miss a change or report a false error. Only the uncached checks count toward merge and publication.

```sh
scripts/check.sh              # every package
scripts/check.sh bytes http   # some packages
scripts/packages.sh origin/main
```

`check.sh` type-checks the entry file, then runs `PROOF.bend` and `check.bend`. CI checks each package a pull request changes. A change under `.github/` or `scripts/`, and each push to `main`, checks every package. A package with `effs/*.c`, and `http`, `webhooks`, `commands`, `f32array`, and `bits`, also runs `scripts/native-check.sh`. `scripts/pins.sh` fails a pull request whose changed packages import a sibling at a version other than its `VERSION`, or by hash; `scripts/pins.allow` lists the exceptions. It also checks every package version in the root and package READMEs against its current `VERSION`, including prose without an import path. A README-only pull request runs the pin check too.

Packages with `effs/*.c`, and `commands`, `webhooks`, `f32array`, and `bits`, run native checks on Linux x64 and macOS arm64. The macOS matrix uses the same changed-package list and starts no job when that list has none of these packages. Both platforms use the Bun version set in `.github/workflows/ci.yml`.
The DNS acceptance check resolves a numeric IPv6 loopback fixture through the OS resolver. It needs no public DNS service.
HTTP and Wire CA and mTLS acceptance, and Hairpin CA acceptance, run on Linux x64 and macOS arm64 in both native and JavaScript lanes. The macOS acceptance jobs run only when their package is in the changed-package list.

CI installs the Bend version pinned in `scripts/install-bend.sh`. To move to a new Bend, change `VER` and `SHA` in that script.

On each push to `main`, a package that passes its checks is published as `bend-kit-<package>@<VERSION>` unless that version is already on the hub. If the hub has that version with different files, the job fails and `VERSION` must rise. Pull requests run `scripts/publish.sh --check` and publish nothing.
