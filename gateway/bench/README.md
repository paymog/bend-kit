# Gateway benchmark

This times the hot path of the gateway: a guarded cache hit. Each request is authorized, takes one unit of admission, reads a fresh entry, and gives the unit back. It compares `gateway` against the obvious loop over each language's standard hash map.

## Run

```sh
python3 run.py      # 3 runs per variant, best
python3 run.py 5    # 5 runs
python3 run.py 1 2  # 1 run at 4 rounds; check every supported op
```

The second argument sets log2(rounds). It defaults to 10. Small runs use the same operations and checksum checks as the default run.

You need `bend` (2.0.40), `cargo`, `bun`, `node`, and `python3`. Nothing is installed: every baseline uses only its standard library. Binaries go to `out/`, which git ignores. `run.py` exits non-zero if a build fails, or if two programs disagree on the checksum.

## The op

Each program fills 64 keys, `k0` to `k63`, with the key itself as the value. Then it runs R = 2^10 rounds; a round requests every key 8 times. That is 524,288 requests, and every one is allowed and hits. The checksum is the sum of the lengths of the values served, in u32.

| language | authorize | admit | read |
|---|---|---|---|
| Bend | `Az.granted` on a deny-overrides policy (in `G.begin`) | `Res.reserve`, `Res.combine`, then `Res.split` and `Res.release` | `Cache.read` |
| Rust | `roles.iter().any(...)` | a `u32` counter | `std::collections::HashMap::get`, then an expiry compare |
| JavaScript | `Array.includes` | a counter | `Map.get`, then an expiry compare |
| Python | `in` on a list | a counter | `dict.get`, then an expiry compare |

C has no standard hash map, and no single library is the obvious choice, so C is left out.

## Results

M4 Pro, 2026-12-31. Best of three runs (`python3 run.py`), in ms. Bend used the default 12 workers.

Bend 2.0.40, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. The measured copy uses authz 0.1.0.0, resources 0.1.0.1, cache 0.5.2.0, collections 0.4.2.0, time 0.6.4.0, int 0.3.3.0, and bytes 0.4.6.0.

| op | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| guarded hit | 5.8 | 4.8 | 7.3 | 52.1 | 75.9 |

Every program prints the checksum 1490944.

## Reading it

The core took 75.6 ms before the gateway changes. It builds keys before the clock starts and passes each target straight through. It spends no time in HTTP, Camber or Hairpin. In separate runs, bypassing authorization saved about 10 ms and substituting a known hit for the lookup saved about 56 ms. These estimates include changes in how the compiler handles shared values.

A separate probe added the app’s `request` and `entry.res` to this loop, with HTTP 0.50.3.0, two owned headers (`x-subject: alice`, `x-roles: reader`) shared across each group of eight reads, and the byte length of the response as the checksum input. This took 214.2 ms before and 147.5 ms after reusing the single role and constructing the response header directly. With only request conversion added, the time fell from 184.1 to 121.0 ms. With only response conversion added, it fell from 101.6 to 96.6 ms. These probes exclude Camber dispatch and actor calls. Hairpin runs only on misses.

- The work differs. The baselines check a role and move a counter. `gateway` evaluates an `authz` policy tree, keeps the lent units in an affine joined grant, and reads a `cache` slot with generations. Those are what the laws are about.
- Keys are Bend `String`s, which are lists of characters. A cache read walks an `OMap` and compares keys character by character; the baselines hash the key once.
- The tree walk is the main cost: with a constant in place of the lookup, the same loop takes 5.0 ms. Each level opens a node that the cache still owns, which costs about ten atomic count changes. A hash trie in place of the tree saved only 4 ms.
- The Bend loop passes clock 0, because the pure core takes the clock as an argument. The baselines compare against a constant too.

## Caveats

- Bend times itself with `Time.mono`. It reads R from argv, so the work cannot run before the clock starts.
- One machine, one size, every request a hit. The served app adds the Camber dispatch, one `Gate` actor call, and the socket; this bench does not time those.
