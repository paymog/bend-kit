# Collections benchmark

This times insert and lookup on `OMap` and `HMap`, push and index on `Vec`, push and pop on `Deque`, and push and pop on `Heap`. It compares each against the closest standard-library container in Rust, Python, and JavaScript, plus `sortedcontainers` for Python and `js-sdsl` for JavaScript sorted maps.

## Run

```sh
python3 run.py      # best of 3 for each operation and language
python3 run.py 5    # 5 runs
```

You need `bend`, `rustc`, `bun`, `node`, `npm`, `uv`, and `python3`. `run.py` installs `js-sdsl@4.4.2` into `out/js` and uses `uv` to run Python with `sortedcontainers==2.4.0`. Binaries also go to `out/`, which git ignores. It exits non-zero if a build or install fails, or if two programs disagree on a checksum.

## The ops

Every op uses N = 2^20 elements. `bench.rs`, `bench.py`, and `bench.ts` take log2(N) as their first argument and the operation name as their second. `bench.bend` has N built in and takes the zero-based operation index from the table below. Keys come from the LCG `x = x*1664525 + 1013904223` (mod 2^32), seeded with 1. Its first N outputs are distinct. Checksum math is u32 and wraps. `mix(acc, x)` is `acc*31 + x`.

| op | work | checksum |
|---|---|---|
| `omap_put` | put key `x_i` with value `i`, for i < N | size |
| `omap_get` | get every key in the same order | sum of the values |
| `hmap_put` | put key `x_i` with value `i`, using `x_i` as its hash | size |
| `hmap_get` | get every key in the same order | sum of the values |
| `vec_push` | push 0..N-1 onto an empty vector | length |
| `vec_get` | N reads at index `x_i >> 12` | sum of the values |
| `deque_push` | push 0..N-1 onto the back | length |
| `deque_pop` | pop N/2 from the front, then N/2 from the back | `mix` over the popped values |
| `heap_push` | push `x_i` onto a min-heap, for i < N | size |
| `heap_pop` | pop every element | `mix` over the popped values, in ascending order |
| `aheap_push`, `aheap_pop` | same workloads with Bend's single-owner array heap | same checksums as `heap_push`, `heap_pop` |

| language | omap | hmap | vec | deque | heap |
|---|---|---|---|---|---|
| Bend | `OMap` | `HMap` | `Vec` | `Deque` | `Heap`, `AHeap` |
| Rust | `BTreeMap` | `HashMap` | `Vec` | `VecDeque` | `BinaryHeap<Reverse<u32>>` |
| Python | `sortedcontainers.SortedDict` | `dict` | `list` | `collections.deque` | `heapq` |
| JavaScript | `js-sdsl.OrderedMap` | `Map` | `Array` | `js-sdsl.Deque` | `js-sdsl.PriorityQueue` |

C is left out: its standard library has no containers, and no single commonly used C library covers the same set of containers. Python's standard library has no sorted map, so omap uses `sortedcontainers.SortedDict`. `SortedDict` is a `dict` plus a sorted key list: `omap_put` pays for the sorted insert, but `omap_get` is a hash lookup, not a tree search. JavaScript uses `js-sdsl` for the ordered map, deque, and min-heap; its standard library has no equivalent.

Each operation starts in a fresh process. A get or pop builds its own input before starting the clock. A previous workload can leave scattered free memory that makes the next operation look slow. For example, the old runner charged `deque_pop` for that effect even though the deque code did not change.

Bend stops the clock before reading the size after a push or put. That matters for `Deque.length`, which walks the lists.

## Results

Apple M4 Pro, macOS 27.2.1, 2026-12-30. Best of three runs (`python3 run.py 3`), in ms.

Versions: Bend 2.0.40, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, js-sdsl 4.4.2, Python 3.15.2, sortedcontainers 2.4.0.

| op | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| omap_put | 106.7 | 407.8 | 539.5 | 1,263.4 | 591.7 |
| omap_get | 105.6 | 294.2 | 584.7 | 241.7 | 492.9 |
| hmap_put | 23.9 | 39.9 | 103.0 | 167.5 | 134.9 |
| hmap_get | 12.2 | 32.5 | 68.6 | 246.0 | 26.1 |
| vec_push | 0.6 | 4.8 | 9.3 | 34.3 | 1.2 |
| vec_get | 1.1 | 8.7 | 6.3 | 371.2 | 1.2 |
| deque_push | 0.6 | 5.8 | 7.1 | 36.5 | 2.4 |
| deque_pop | 0.8 | 9.6 | 10.9 | 119.9 | 8.7 |
| heap_push | 9.8 | 26.6 | 23.6 | 185.7 | 166.9 |
| aheap_push | 9.8 | 26.6 | 23.6 | 185.7 | 11.3 |
| heap_pop | 51.9 | 184.9 | 119.0 | 1,482.5 | 750.6 |
| aheap_pop | 51.9 | 184.9 | 119.0 | 1,482.5 | 59.2 |

The heap rows were measured together on 2026-12-31. Only the Bend implementation changes between the two rows for each operation.

The hash map rows were measured together on 2026-12-31. The Bend map stays alive until after the lookup timer stops, when the bench checks its size. The old `hmap_get` also timed freeing the trie and took 363.6 ms on the same machine. The trie itself has not changed.

Every program that runs an op prints the same checksum:

| op | checksum |
|---|---:|
| omap_put | 1048576 |
| omap_get | 4294443008 |
| hmap_put | 1048576 |
| hmap_get | 4294443008 |
| vec_push | 1048576 |
| vec_get | 331289856 |
| deque_push | 1048576 |
| deque_pop | 4018143232 |
| heap_push | 1048576 |
| heap_pop | 3458314104 |

## Reading it

- `HMap` follows one hash bit at a time. Its trie path is bounded by 32 bits, but collision buckets require a linear scan.
- `Vec` sits on `Array`, and `Deque` uses two lists with O(1) amortized ends.
- `OMap` balances a tree at each insertion or deletion. `Heap` is a tree of nodes, not an array.

## String keys

`string.bend` uses 65,536 `String` keys that share the prefix `object/`, ordered by `Order.string`. Only Bend runs it. Build it with `bend string.bend -o out/string`. Run `out/string put` and `out/string get` separately. The size is 65,536 and the lookup sum is 2,147,450,880. Best of three on the same machine, in ms:

| op | 0.4.0.0 | 0.4.1.0 |
|---|---:|---:|
| put | 167.9 | 103.0 |
| get | 145.6 | 92.1 |

## Caveats

- Bend times itself with `Time.mono`, a nanosecond clock.
- One machine, one size, one thread. These measure the containers, not a program that uses them.
