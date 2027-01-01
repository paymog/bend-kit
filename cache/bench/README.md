# Cache benchmark

This times the hot path of a keyed cache: store a fetched value for a key, then read it back while it is fresh. It compares `cache` against TTL caches in Rust, Python, and JavaScript.

## Run

```sh
python3 run.py      # 3 runs per variant, best
python3 run.py 5    # 5 runs
python3 run.py 1 2  # 1 run at 4 rounds; check every supported op
```

The second argument sets log2(rounds). It defaults to 12. Small runs use the same operations and checksum checks as the default run.

You need `bend` (2.0.40), `cargo`, `bun`, `node`, `npm`, and `python3`. `run.py` installs `lru-cache@11.5.3` into `out/js` and `cachetools==7.2.1` into `out/py`, and cargo fetches `moka`. Binaries go to `out/`, which git ignores. It exits non-zero if a build or install fails, or if two programs disagree on the checksum.

## The op

Each program runs R = 2^12 rounds over 64 keys, `k0` to `k63`. A round stores version `i + 1` for every key, then reads every key 8 times. That is 64 stores and 512 reads a round, 2,359,296 operations in all. Every read hits. The checksum is the sum of the values read, in u32.

| language | store | read |
|---|---|---|
| Bend | `Cache.start`, then `Cache.complete` with `Found{v, v}` | `Cache.read` |
| Rust | `moka::sync::Cache::insert` | `get` |
| Python | `cachetools.TTLCache.__setitem__` | `get` |
| JavaScript | `lru-cache` `set` | `get` |

No standard library has a cache with expiry, so each baseline is the most used TTL cache for its language: `moka` 0.12.16 for Rust, `cachetools` 7.2.1 for Python, and `lru-cache` 11.5.3 for JavaScript. C has neither a standard nor a dominant TTL cache library, so C is left out. Each baseline has a TTL of about 11 days, and the Bend policy has a TTL of 1,000,000 clock units, so nothing expires.

## Results

M4 Pro, 2026-12-30. Best of three runs (`python3 run.py`), in ms. Bend used the default 12 workers.

Bend 2.0.40, rustc 1.100.1, moka 0.12.16, Bun 1.4.4, Node 24.22.1, lru-cache 11.5.3, Python 3.15.2, cachetools 7.2.1. The measured copy uses collections 0.4.1.0 and time 0.6.3.0 (int 0.3.2.0, bytes 0.4.4.0).

| op | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| fill + read | 167.3 | 39.3 | 37.0 | 1,414.9 | 71.0 |

Every program prints the checksum 1048576.

## Reading it

Before fusing writes, the same workload took 84.5 ms with collections 0.4.1.0. A read still searches once. Start and complete each used to search twice, once to look up the slot and once to put it back. Each now searches once. With just one read per store instead of eight, the time fell from 47.3 to 35.8 ms.

- The work differs. `cache` also issues a generation for each fetch and checks it at completion; the baselines do not. The baselines read the clock on each operation; the Bend loop passes clock 0, because the pure core takes the clock as an argument.
- Keys are Bend `String`s, which are lists of characters. A lookup walks an `OMap` and compares keys character by character. `lru-cache` and `moka` hash the key once. A cache keyed by a `U32` or by `Bytes` would be faster; this one keeps `String` keys because config keys and URLs are short text.
- `moka` is thread-safe and pays for synchronization on each call. The Bend loop has one owner and takes no lock.

## Caveats

- Bend times itself with `Time.mono`. It reads R from argv, so the work cannot run before the clock starts.
- One machine, one size, every read a hit.
