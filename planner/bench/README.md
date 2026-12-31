# Planner benchmark

This times the hot path of `planner`: the plan of one target whose closure is a whole graph. It compares `plan.fast` against a topological sort from a standard or popular library in Rust, Python, and JavaScript. A second, Bend-only program times the parallel run model that `build` drives.

## Run

```sh
python3 run.py          # 3 runs per variant, 16 plans per run, best time
python3 run.py 5 16     # 5 runs, 16 plans per run
```

You need `bend` (2.0.40), `cargo`, `bun`, `node`, `npm`, and `python3`. `run.py` installs `toposort@2.0.2` into `out/js`, and cargo fetches `petgraph`. Binaries go to `out/`, which git ignores. It exits non-zero if a build or install fails, or if two programs disagree on the checksum.

## The op

The graph has 1,000 nodes, `n0` to `n999`. Node `ni` requires `n(i+1)`, `n(i+2)`, and `n(i+3)` when they exist, so there are 2,994 edges and `n0` reaches every node. Each program plans the graph 16 times. The checksum adds, for each planned node, 1 plus its number, in u32.

| language | op |
|---|---|
| Bend | `plan.fast(~String, ~String.eq, ~Order.string, g, ["n0"])`: the closure and a dependency order, with numbered nodes and two arrays for open and finished nodes |
| Rust | `petgraph` 0.8.3: build a `DiGraph` from the ids through a `HashMap`, then `algo::toposort` |
| Python | `graphlib.TopologicalSorter`: `add` each node, then `static_order` |
| JavaScript | `toposort` 2.0.2: build the edge list, then `toposort(edges)` |

C has neither a standard nor a dominant topological sort library, so C is left out.

## Results

M4 Pro, macOS 27.2.1, 2026-12-31. Best of three separate processes per language (`python3 run.py 3 16`), in ms. Both Bend programs used local collections 0.4.1.0 and time 0.6.2.0.

Versions: Bend 2.0.40, rustc 1.100.1, petgraph 0.8.3, Bun 1.4.4, Node 24.22.1, toposort 2.0.2, Python 3.15.2.

| op | Rust | Bun | Node | Python | Bend |
|---|---:|---:|---:|---:|---:|
| plan x16 | 1.6 | 8.7 | 12.1 | 23.0 | 17.7 |

Every program prints the checksum 8008000.

## Reading it

- Each plan inserts 1,000 nodes into one ordered map, down from 3,000 inserts across three maps. Each edge and the target need one lookup by string. The walk uses the resulting number to check and update the open path and the finished set.
- Building the map and resolving the same 2,995 references without a walk took 14.6 ms for 16 rounds. The output checksum alone took 0.5 ms. String comparisons and reference counting in the shared map account for most of the remaining cost.
- `plan` compares ids O(n²) times and checks its result again. `plan.fast` answers exactly as `plan` (law `plan_index`), and the completeness laws prove that the check always passes, so `plan.fast` leaves it out.
- `graphlib` and `toposort` sort every node they are given. `plan.fast` visits only the closure of the targets; here the closure is the whole graph.

## Caveats

- Bend times itself with `Time.mono`. It reads the plan count from argv, so the work cannot run before the clock starts.
- One machine, one graph shape, one size.

## The run model

`par.bend` plans the same graph, then runs the pure parallel model over the plan: every node is stale, at most four run at once, and each command succeeds. The baselines have no equivalent, so this program is Bend only.

```sh
mkdir -p out
bend par.bend -o out/par
for i in 1 2 3; do out/par 16; done
```

Best of three processes, in ms. Each round builds one graph index and shares it between planning and execution, as `build` does. The checksum adds, for each status, 1 plus its node number: 8008000.

| op | `par.fast` (ordered maps) |
|---|---:|
| plan and run x16 | 44.0 |

`par` looks up each status and prerequisite in lists, so one run takes O(n²) comparisons. `par.fast` keeps the statuses, the graph, and the stale set in `OMap`s; law `par_index` proves that it runs as `par`. The running set stays a list, because it holds at most `limit` nodes.
