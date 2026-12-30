# Runner benchmark

This times replay at `open`: scanning the journal's frames, checking each CRC-32, decoding each record, and applying it to the queue. Replay is the runner's CPU hot path. A live transition is one fsync, which the disk dominates.

It replays the bench log three ways: as written, as `compact` leaves it (one frame that holds the snapshot of the final state), and a second log in which every job dies.

## Run

```sh
flock /tmp/bend-kit-bend.lock python3 run.py        # best of 3, 2^16 jobs
flock /tmp/bend-kit-bend.lock python3 run.py 5 14   # best of 5, 2^14 jobs
```

You need `bend` (2.0.40), `cargo`, and `python3`. Cargo fetches `crc32fast` 1.5.0. Binaries go to `out/`, which git ignores. It exits non-zero if a build fails, a program prints no result, or two programs disagree on a row's checksum or counts.

## Input

J = 2^16 jobs, so the log holds 3 × 2^16 = 196,608 records:

1. For each job i: `Enqueue{deadline = (i * 37) mod 1024, payload = i as u32le}`.
2. J rounds of `Select{1024}`, then, for the selected ticket, `Complete{id}` in the first J/2 rounds and `Requeue{id, 2048 + k}` in round k after that.

The `dead` log holds 3.75 × J records + 1, and every ticket dies:

1. The same J enqueues.
2. J rounds of `Select{1024}`, then `Abandon{id, WhyFailed, at = k}` for the selected ticket in round k.
3. In the order they died: `Cancel{id}` for the first J/4; one `Purge{J/2}`, which drops the next J/4; then `Revive{id, 4096 + k}` for the last J/2.

Each `Cancel` and `Revive` finds its dead ticket by id, so this row grows with the dead tickets as a replay grows with the pending ones.

The records and frames are as `runner.bend` and `journal` write them. Each program builds the log before the timer starts. The generators find the selected ids by sorting on (deadline, id); Bend runs the runner's own `step`. Bend also builds the compacted journal before the timer: `J.frame(R.encode.snap(state))`.

The timed region scans every frame, checks `~len` and the CRC-32, decodes the record, applies it, and then sums `id * 31 + deadline` over the pending tickets, mod 2^32.

| language | replay |
|---|---|
| Bend | `J.replay.bytes` folding `R.replay.step`: the code that `open` runs |
| Rust | `crc32fast` 1.5.0, `std::collections::BinaryHeap`, `HashMap`, `HashSet` |
| Python | `zlib.crc32`, `struct.unpack_from`, `heapq`, `dict`, `set` |

C and JavaScript are left out: neither standard library has a priority queue, and the replay needs a dynamic one. Only Bend has the `compacted` row: the baselines have no snapshot format, and writing one would be a second runner. The baselines keep dead tickets in a hash map. The `dead` log cancels only dead tickets, so their `Cancel` does not take a ticket from the heap.

## Results

macOS 27.2.1 arm64, 2026-12-30. Best of three, in ms. Each operation ran in its own process. Multiples are relative to the fastest cell. Bend 2.0.40 used 12 workers (the native default); Rust 1.100.1 with crc32fast 1.5.0 and Python 3.15.2 ran single-threaded.

These figures use local sibling sources at `0e61af759a`, not the older hub pins: collections 0.4.1.0, scheduler 0.8.0.0 built with that heap, journal 0.5.2.0, bytes and hash 0.4.4.0, encoding 0.6.4.0, time 0.6.3.0, int 0.3.2.0, retry 0.3.0.0, resources 0.1.0.1, fmt 0.1.1.0 and lemmas 0.1.5.1. `run.py` uses the checkout's imports. For this run, the benchmark and its dependencies used relative imports of those sibling files throughout.

| op | Rust | Python | Bend |
|---|---:|---:|---:|
| replay | 9.1 (1.0x) | 126.1 (13.8x) | 96.7 (10.6x) |
| dead | 13.0 (1.4x) | 164.0 (17.9x) | 149.2 (16.3x) |
| compacted | - | - | 94.3 (10.3x) |

All checksums agreed: `607518720` for `replay` and `compacted`, `674627584` for `dead`. Both logs end at `32768/65536` (pending tickets / next id).

### Snapshot scaling

Run `out/bend <log2(jobs)> compacted` once per sample after building. The snapshot holds half as many pending tickets as jobs, one retry entry per ticket and no dead tickets.

| jobs | compacted ms |
|---:|---:|
| 2,048 | 2.24 |
| 4,096 | 4.77 |
| 8,192 | 9.96 |
| 16,384 | 20.44 |

With the same sibling sources and isolated processes, the old runner took 119.5 ms for replay, 178.0 ms for dead and 37,154.5 ms for compacted at 65,536 jobs. The old snapshot checks compared every pair of live ids and scanned the queue again for each retry key. Restore now builds one ordered set of live ids and reuses it for those checks and for dead-ticket lookups. The set costs O(n) extra space and O(n log(n + 1)) time to build for n live tickets.

On this workload restoring a snapshot takes about as long as replaying the log. Replay updates a heap and an ordered retry map. `dead` also updates a hash trie. Neither workload includes a live worker pool or fsync. Bend uses `Time.mono` and reads the size and operation from argv. Log construction is outside the timer.

## Hostile snapshot buckets

Run `flock /tmp/bend-kit-bend.lock bend snapshot.bend` from this folder. It decodes 10,000 dead tickets twice: one descending bucket with ids `i * 2^32`, and 10,000 separate buckets. Both rows must print count `10000`. Snapshot construction is outside the timers. This uses the same decoder as `open`, without journal framing.

On 2026-11-19, macOS arm64, Bend 2.0.38's Bun lane: the old decoder (`bend-kit-runner@0.15.0.0`) took 819.9 ms for the colliding bucket. The new decoder took 41.8 ms for that bucket and 55.4 ms for separate buckets. This is one run, not a cross-language comparison. The old check made 49,995,000 pairwise equality calls. Sorting and adjacent comparisons replace that quadratic walk.

With next-id validation on Bend 2.0.40, the same 10,000-ticket smoke took 55.4 ms for the colliding bucket and 50.5 ms for separate buckets on 2026-11-27. Both counts were `10000`. The fixtures now place the next counter above every stored key and ticket id.
