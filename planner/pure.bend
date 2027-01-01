# Pure dependency planning, invalidation, and scheduling.
import Base
import bend-kit-collections@0.4.2.0/omap.bend as OMap
import bend-kit-collections@0.4.2.0/order.bend as Order

# A node and the nodes it requires. Its prerequisites must succeed before it runs.
type Node<-K: Data> is Data:
  Node{id: K, deps: List<&2, K>}

type Error<-K: Data> is Data:
  # node is undefined; chain is the requirement path from a target to the node that names it.
  Missing{node: K, chain: List<&2, K>}
  # Each node requires the next, and the last is the first.
  Cycle{path: List<&2, K>}
  # The candidate failed the plan check. This is a planner bug.
  Refused{}

type Status is Data:
  # The command ran and exited 0.
  Built{}
  # The node was not stale, so its command did not run.
  Fresh{}
  # The command ran and failed.
  Failed{}
  # The node is undefined, or a prerequisite did not succeed.
  Skipped{}

type Entry<-K: Data> is Data:
  Entry{node: K, status: Status}

type Action is Data:
  # Run the command, then record Built or Failed.
  Run{}
  # Record this status without a run.
  Mark{status: Status}
  # The node already has a status.
  Pass{}

def when(-A: Type, rest: Unit -> A, hit: Bool, yes: A) -> A:
  match hit:
    case True{}:
      yes
    case False{}:
      rest(Unit{})

# eq(k, x) for some x of xs.
def member(~K: Data, ~eq: K -> K -> Bool, xs: List<&2, K>, +k: K) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, t}:
      when(Bool, u => member(~K, ~eq, t, k), eq(k, x), True{})

# Every x of xs is a member of ys.
def all_in(~K: Data, ~eq: K -> K -> Bool, xs: List<&2, K>, +ys: List<&2, K>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(member(~K, ~eq, ys, x), all_in(~K, ~eq, t, ys))

# Some x of xs is a member of ys.
def any_in(~K: Data, ~eq: K -> K -> Bool, xs: List<&2, K>, +ys: List<&2, K>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, t}:
      Bool.or(member(~K, ~eq, ys, x), any_in(~K, ~eq, t, ys))

# No element occurs twice.
def distinct(~K: Data, ~eq: K -> K -> Bool, xs: List<&2, K>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +t}:
      Bool.and(Bool.not(member(~K, ~eq, t, x)), distinct(~K, ~eq, t))

def rev(-K: Data, xs: List<&2, K>, acc: List<&2, K>) -> List<&2, K>:
  match xs:
    case Nil{}:
      acc
    case Con{x, t}:
      rev(K, t, x <> acc)

def cat(-K: Data, xs: List<&2, K>, ys: List<&2, K>) -> List<&2, K>:
  match xs:
    case Nil{}:
      ys
    case Con{x, t}:
      x <> cat(K, t, ys)

# The prerequisites of the first node named k; None when no node is.
def deps(~K: Data, ~eq: K -> K -> Bool, g: List<&2, Node<K>>, +k: K) -> Maybe<&2, List<&2, K>>:
  match g:
    case Nil{}:
      None{}
    case Con{Node{+id, +ds}, t}:
      when(Maybe<&2, List<&2, K>>, u => deps(~K, ~eq, t, k), eq(k, id), Some{ds})

def deps.or_nil(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +k: K) -> List<&2, K>:
  Maybe.default(&2, List<&2, K>, deps(~K, ~eq, g, k), Nil{})

# Plan check
# ----------

def ordered.node(~K: Data, ~eq: K -> K -> Bool, m: Maybe<&2, List<&2, K>>, +done: List<&2, K>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{ds}:
      all_in(~K, ~eq, ds, done)

# Each node is defined, is not in done, and has every prerequisite in done; it then joins done.
def ordered(~K: Data, ~eq: K -> K -> Bool, p: List<&2, K>, +g: List<&2, Node<K>>, +done: List<&2, K>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(Bool.not(member(~K, ~eq, done, x)),
        Bool.and(ordered.node(~K, ~eq, deps(~K, ~eq, g, x), done),
          ordered(~K, ~eq, t, g, x <> done)))

# Over the plan reversed: each node is in want, a target or a prerequisite of a later node.
def needed(~K: Data, ~eq: K -> K -> Bool, r: List<&2, K>, +g: List<&2, Node<K>>, +want: List<&2, K>) -> Bool:
  match r:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(member(~K, ~eq, want, x), needed(~K, ~eq, t, g, cat(K, deps.or_nil(~K, ~eq, g, x), want)))

# p is a dependency order of exactly the closure of ts.
def valid(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +ts: List<&2, K>, +p: List<&2, K>) -> Bool:
  Bool.and(ordered(~K, ~eq, p, g, Nil{}),
    Bool.and(needed(~K, ~eq, rev(K, p, Nil{}), g, ts), all_in(~K, ~eq, ts, p)))

# Planning
# --------

# The open path from the node eq to k, nearest last, then acc.
def cyc(~K: Data, ~eq: K -> K -> Bool, path: List<&2, K>, +k: K, +acc: List<&2, K>) -> List<&2, K>:
  match path:
    case Nil{}:
      acc
    case Con{+x, t}:
      when(List<&2, K>, u => cyc(~K, ~eq, t, k, x <> acc), eq(k, x), x <> acc)

def cycle(~K: Data, ~eq: K -> K -> Bool, path: List<&2, K>, +k: K) -> Error<K>:
  Cycle{cyc(~K, ~eq, path, k, [k])}

def go.node(-K: Data, -R: Type, m: Maybe<&2, List<&2, K>>, missing: Unit -> R, child: List<&2, K> -> R) -> R:
  match m:
    case None{}:
      missing(Unit{})
    case Some{dd}:
      child(dd)

def go.open(-K: Data, -R: Type, open: Bool, m: Unit -> Maybe<&2, List<&2, K>>, loop: Unit -> R, missing: Unit -> R, child: List<&2, K> -> R) -> R:
  match open:
    case True{}:
      loop(Unit{})
    case False{}:
      go.node(K, R, m(Unit{}), missing, child)

# One node d: skip it when done, report a cycle when open, report it when missing, else visit its prerequisites.
def go.at(
  -K: Data, -R: Type, seen: Bool, open: Unit -> Bool, m: Unit -> Maybe<&2, List<&2, K>>,
  skip: Unit -> R, loop: Unit -> R, missing: Unit -> R, child: List<&2, K> -> R
) -> R:
  match seen:
    case True{}:
      skip(Unit{})
    case False{}:
      go.open(K, R, open(Unit{}), m, loop, missing, child)

def go.then(-K: Data, r: Result<&2, &2, Error<K>, List<&2, K>>, k: List<&2, K> -> Result<&2, &2, Error<K>, List<&2, K>>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{x}:
      k(x)

def go.out(-K: Data, ds: List<&2, K>, done: List<&2, K>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match ds:
    case Nil{}:
      Done{done}
    case Con{d, t}:
      Fail{Refused{}}

# A depth-first walk of ds. path holds the open nodes, nearest first; done the finished ones, last first.
# Each level of path costs one unit of fuel.
def go(
  ~K: Data, ~eq: K -> K -> Bool, fuel: Nat, ds: List<&2, K>, +g: List<&2, Node<K>>,
  +path: List<&2, K>, +done: List<&2, K>
) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match fuel:
    case 0n:
      go.out(K, ds, done)
    case 1n+(+f):
      match ds:
        case Nil{}:
          Done{done}
        case Con{+d, +rest}:
          go.at(K, Result<&2, &2, Error<K>, List<&2, K>>, member(~K, ~eq, done, d), u => member(~K, ~eq, path, d), u => deps(~K, ~eq, g, d),
            u => go(~K, ~eq, 1n+f, rest, g, path, done),
            u => Fail{cycle(~K, ~eq, path, d)},
            u => Fail{Missing{d, rev(K, path, Nil{})}},
            dd => go.then(K, go(~K, ~eq, f, dd, g, d <> path, done), r => go(~K, ~eq, 1n+f, rest, g, path, d <> r)))

def plan.ok(-K: Data, c: Bool, p: List<&2, K>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match c:
    case True{}:
      Done{p}
    case False{}:
      Fail{Refused{}}

def plan.check(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +ts: List<&2, K>, r: Result<&2, &2, Error<K>, List<&2, K>>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{out}:
      +p = rev(K, out, Nil{})
      plan.ok(K, valid(~K, ~eq, g, ts, p), p)

# The closure of ts in dependency order, each node once; or why there is none.
# A path never repeats a node, and each node on it is defined, so one level per node is enough fuel.
def plan(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +ts: List<&2, K>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  plan.check(~K, ~eq, g, ts, go(~K, ~eq, 1n+List.length(&2, Node<K>, g), ts, g, Nil{}, Nil{}))

# Indexed planning
# ----------------
# The same plan in O(n log n) comparisons: one ordered map resolves keys to array slots.

def idx(~K: Data, ~cmp: K -> K -> Cmp, xs: List<&2, K>) -> OMap.OSet(K):
  match xs:
    case Nil{}:
      OMap.OSet.new(K)
    case Con{+x, t}:
      OMap.OSet.add(~K, ~cmp, idx(~K, ~cmp, t), x)

type Ranked<-K: Data> is Data:
  Ranked{slot: U32, deps: List<&2, K>}

def GraphIndex(-K: Data) -> Data:
  OMap.OMap<K, Ranked<K>>

# Number nodes in input order. Insert the first definition last so it wins.
def number(~K: Data, ~cmp: K -> K -> Cmp, g: List<&2, Node<K>>, +i: U32) -> GraphIndex(K):
  match g:
    case Nil{}:
      OMap.OMap.new(K, Ranked<K>)
    case Con{Node{id, ds}, t}:
      OMap.OMap.put(~K, ~Ranked<K>, ~cmp, number(~K, ~cmp, t, (i + 1 : U32)), id, Ranked{i, ds})

def gidx(~K: Data, ~cmp: K -> K -> Cmp, g: List<&2, Node<K>>) -> GraphIndex(K):
  number(~K, ~cmp, g, 0)

def lookup(~K: Data, ~cmp: K -> K -> Cmp, gi: GraphIndex(K), d: K) -> Maybe<&2, Ranked<K>>:
  OMap.OMap.get(~K, ~Ranked<K>, ~cmp, gi, d)

def links(-K: Data, m: Maybe<&2, Ranked<K>>) -> Maybe<&2, List<&2, K>>:
  match m:
    case None{}:
      None{}
    case Some{Ranked{i, ds}}:
      Some{ds}

def slot(-K: Data, m: Maybe<&2, Ranked<K>>) -> U32:
  match m:
    case None{}:
      0
    case Some{Ranked{i, ds}}:
      i

# A bucket retains its keys so even wrapped node numbers cannot alias.
type Walk<-K: Data> is Type:
  Walk{done: List<&2, K>, di: Array<List<&2, K>>, pi: Array<List<&2, K>>}

type Visit<-K: Data> is Type:
  Stop{result: Result<&2, &1, Error<K>, Walk<K>>}
  Skip{walk: Walk<K>}
  Descend{deps: List<&2, K>, slot: U32, saved: List<&2, K>, walk: Walk<K>}

def fast.open(~K: Data, ~eq: K -> K -> Bool, open: Bool, m: Maybe<&2, List<&2, K>>, path: List<&2, K>, +d: K, +i: U32, +saved: List<&2, K>, w: Walk<K>) -> Visit<K>:
  match open:
    case True{}:
      Stop{Fail{cycle(~K, ~eq, path, d)}}
    case False{}:
      match m:
        case None{}:
          Stop{Fail{Missing{d, rev(K, path, Nil{})}}}
        case Some{dd}:
          match w:
            case Walk{done, di, pi}:
              Descend{dd, i, saved, Walk{done, di, Array.set(List<&2, K>, pi, i, d <> saved)}}

def fast.path(~K: Data, ~eq: K -> K -> Bool, r: Array<List<&2, K>> & List<&2, K>, m: Maybe<&2, List<&2, K>>, path: List<&2, K>, +d: K, i: U32, done: List<&2, K>, di: Array<List<&2, K>>) -> Visit<K>:
  (pi, +saved) = r
  fast.open(~K, ~eq, member(~K, ~eq, saved, d), m, path, d, i, saved, Walk{done, di, pi})

def fast.seen(~K: Data, ~eq: K -> K -> Bool, seen: Bool, m: Maybe<&2, List<&2, K>>, path: List<&2, K>, d: K, +i: U32, w: Walk<K>) -> Visit<K>:
  match seen:
    case True{}:
      Skip{w}
    case False{}:
      match w:
        case Walk{done, di, pi}:
          fast.path(~K, ~eq, Array.get(List<&2, K>, pi, i), m, path, d, i, done, di)

def fast.done(~K: Data, ~eq: K -> K -> Bool, r: Array<List<&2, K>> & List<&2, K>, m: Maybe<&2, List<&2, K>>, path: List<&2, K>, +d: K, i: U32, done: List<&2, K>, pi: Array<List<&2, K>>) -> Visit<K>:
  (di, bucket) = r
  fast.seen(~K, ~eq, member(~K, ~eq, bucket, d), m, path, d, i, Walk{done, di, pi})

def fast.node(~K: Data, ~eq: K -> K -> Bool, +m: Maybe<&2, Ranked<K>>, path: List<&2, K>, d: K, w: Walk<K>) -> Visit<K>:
  match w:
    case Walk{done, di, pi}:
      +i = slot(K, m)
      fast.done(~K, ~eq, Array.get(List<&2, K>, di, i), links(K, m), path, d, i, done, pi)

def fast.next(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, r: Result<&2, &1, Error<K>, Walk<K>>, fuel: Nat, ds: List<&2, K>, gi: GraphIndex(K), path: List<&2, K>) -> Visit<K>:
  match r:
    case Fail{e}:
      Stop{Fail{e}}
    case Done{w}:
      match fuel ds:
        case _, Nil{}:
          Stop{Done{w}}
        case 0n, Con{d, t}:
          Stop{Fail{Refused{}}}
        case 1n+f, Con{+d, t}:
          fast.node(~K, ~eq, lookup(~K, ~cmp, gi, d), path, d, w)

def fast.mark(~K: Data, r: Array<List<&2, K>> & List<&2, K>, i: U32, +d: K, done: List<&2, K>, pi: Array<List<&2, K>>) -> Result<&2, &1, Error<K>, Walk<K>>:
  (di, xs) = r
  Done{Walk{d <> done, Array.set(List<&2, K>, di, i, d <> xs), pi}}

def fast.push(~K: Data, r: Result<&2, &1, Error<K>, Walk<K>>, d: K, +i: U32, saved: List<&2, K>) -> Result<&2, &1, Error<K>, Walk<K>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{Walk{done, di, pi}}:
      fast.mark(~K, Array.get(List<&2, K>, di, i), i, d, done, Array.set(List<&2, K>, pi, i, saved))

def fast.out(-K: Data, a: Visit<K>) -> Result<&2, &1, Error<K>, Walk<K>>:
  match a:
    case Stop{r}:
      r
    case _:
      Fail{Refused{}}

def fast.loop(
  ~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, fuel: Nat, ds: List<&2, K>, a: Visit<K>,
  +gi: GraphIndex(K), +path: List<&2, K>
) -> Result<&2, &1, Error<K>, Walk<K>>:
  match fuel:
    case 0n:
      fast.out(K, a)
    case 1n+(+f):
      match ds:
        case Nil{}:
          fast.out(K, a)
        case Con{+d, +rest}:
          match a:
            case Stop{r}:
              r
            case Skip{w}:
              fast.loop(~K, ~eq, ~cmp, 1n+f, rest, fast.next(~K, ~eq, ~cmp, Done{w}, 1n+f, rest, gi, path), gi, path)
            case Descend{+dd, i, saved, w}:
              +child : List<&2, K> = d <> path
              r = fast.loop(~K, ~eq, ~cmp, f, dd, fast.next(~K, ~eq, ~cmp, Done{w}, f, dd, gi, child), gi, child)
              fast.loop(~K, ~eq, ~cmp, 1n+f, rest, fast.next(~K, ~eq, ~cmp, fast.push(~K, r, d, i, saved), 1n+f, rest, gi, path), gi, path)

def go.fast(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, +fuel: Nat, +ds: List<&2, K>, +gi: GraphIndex(K), +path: List<&2, K>, w: Walk<K>) -> Result<&2, &1, Error<K>, Walk<K>>:
  fast.loop(~K, ~eq, ~cmp, fuel, ds, fast.next(~K, ~eq, ~cmp, Done{w}, fuel, ds, gi, path), gi, path)

def any_in.fast(~K: Data, ~cmp: K -> K -> Cmp, xs: List<&2, K>, +s: OMap.OSet(K)) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, t}:
      Bool.or(OMap.OSet.has(~K, ~cmp, s, x), any_in.fast(~K, ~cmp, t, s))

def deps.fast(~K: Data, ~cmp: K -> K -> Cmp, +gi: GraphIndex(K), +x: K) -> List<&2, K>:
  Maybe.default(&2, List<&2, K>, links(K, lookup(~K, ~cmp, gi, x)), Nil{})

def plan.fast.fin(-K: Data, r: Result<&2, &1, Error<K>, Walk<K>>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{Walk{out, di, pi}}:
      Done{rev(K, out, Nil{})}

def depth.go(fuel: Nat, n: U32) -> Nat:
  match fuel:
    case 0n:
      0n
    case 1n+f:
      match n:
        case 0:
          0n
        case _:
          1n+depth.go(f, U32.shr(n))

def depth(+n: Nat) -> Nat:
  depth.go(31n, U32.from_nat(Nat.sub(n, 1n)))

# Pass the node count and index of the same graph, so a build can reuse the index.
def plan.indexed(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, +n: Nat, gi: GraphIndex(K), ts: List<&2, K>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  +h = depth(n)
  plan.fast.fin(K, go.fast(~K, ~eq, ~cmp, 1n+n, ts, gi, Nil{}, Walk{Nil{}, Array.new(List<&2, K>, h, Nil{}), Array.new(List<&2, K>, h, Nil{})}))

# plan, in O(n log n) comparisons when cmp is a total order whose EQ agrees with eq.
# The walk is proved valid, so the check that plan runs is left out.
def plan.fast(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, +g: List<&2, Node<K>>, +ts: List<&2, K>) -> Result<&2, &2, Error<K>, List<&2, K>>:
  plan.indexed(~K, ~eq, ~cmp, List.length(&2, Node<K>, g), gidx(~K, ~cmp, g), ts)

# Invalidation
# ------------

def invalidate.if(-K: Data, hit: Bool, x: K, acc: List<&2, K>) -> List<&2, K>:
  match hit:
    case True{}:
      x <> acc
    case False{}:
      acc

def invalidate.go(~K: Data, ~eq: K -> K -> Bool, p: List<&2, K>, +g: List<&2, Node<K>>, +changed: List<&2, K>, +acc: List<&2, K>) -> List<&2, K>:
  match p:
    case Nil{}:
      acc
    case Con{+x, t}:
      invalidate.go(~K, ~eq, t, g, changed,
        invalidate.if(K, Bool.or(member(~K, ~eq, changed, x), any_in(~K, ~eq, deps.or_nil(~K, ~eq, g, x), acc)), x, acc))

# The nodes of p that changed or require a stale node, latest first.
def invalidate(~K: Data, ~eq: K -> K -> Bool, p: List<&2, K>, +g: List<&2, Node<K>>, +changed: List<&2, K>) -> List<&2, K>:
  invalidate.go(~K, ~eq, p, g, changed, Nil{})

def idx.if(~K: Data, ~cmp: K -> K -> Cmp, hit: Bool, +x: K, s: OMap.OSet(K)) -> OMap.OSet(K):
  match hit:
    case True{}:
      OMap.OSet.add(~K, ~cmp, s, x)
    case False{}:
      s

def invalidate.fast.go(
  ~K: Data, ~cmp: K -> K -> Cmp, p: List<&2, K>, +gi: GraphIndex(K), +ci: OMap.OSet(K), +acc: List<&2, K>, +ai: OMap.OSet(K)
) -> List<&2, K>:
  match p:
    case Nil{}:
      acc
    case Con{+x, t}:
      +hit = Bool.or(OMap.OSet.has(~K, ~cmp, ci, x), any_in.fast(~K, ~cmp, deps.fast(~K, ~cmp, gi, x), ai))
      invalidate.fast.go(~K, ~cmp, t, gi, ci, invalidate.if(K, hit, x, acc), idx.if(~K, ~cmp, hit, x, ai))

def invalidate.indexed(~K: Data, ~cmp: K -> K -> Cmp, p: List<&2, K>, gi: GraphIndex(K), changed: List<&2, K>) -> List<&2, K>:
  invalidate.fast.go(~K, ~cmp, p, gi, idx(~K, ~cmp, changed), Nil{}, OMap.OSet.new(K))

# invalidate, in O(n log n) comparisons when cmp is a total order whose EQ agrees with eq.
def invalidate.fast(~K: Data, ~cmp: K -> K -> Cmp, p: List<&2, K>, +g: List<&2, Node<K>>, +changed: List<&2, K>) -> List<&2, K>:
  invalidate.indexed(~K, ~cmp, p, gidx(~K, ~cmp, g), changed)

# Execution
# ---------

def status(~K: Data, ~eq: K -> K -> Bool, st: List<&2, Entry<K>>, +k: K) -> Maybe<&2, Status>:
  match st:
    case Nil{}:
      None{}
    case Con{Entry{+x, +s}, t}:
      when(Maybe<&2, Status>, u => status(~K, ~eq, t, k), eq(k, x), Some{s})

def Status.ok(s: Status) -> Bool:
  match s:
    case Built{}:
      True{}
    case Fresh{}:
      True{}
    case Failed{}:
      False{}
    case Skipped{}:
      False{}

# Built, Fresh, or Failed: the node was not skipped.
def Status.selected(s: Status) -> Bool:
  match s:
    case Skipped{}:
      False{}
    case _:
      True{}

def ok.at(m: Maybe<&2, Status>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{s}:
      Status.ok(s)

def selected.at(m: Maybe<&2, Status>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{s}:
      Status.selected(s)

# Every node of ds is Built or Fresh in st.
def ready(~K: Data, ~eq: K -> K -> Bool, ds: List<&2, K>, +st: List<&2, Entry<K>>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, t}:
      Bool.and(ok.at(status(~K, ~eq, st, d)), ready(~K, ~eq, t, st))

def decide.ready(go: Bool, stale: Bool) -> Action:
  match go:
    case False{}:
      Mark{Skipped{}}
    case True{}:
      match stale:
        case True{}:
          Run{}
        case False{}:
          Mark{Fresh{}}

def decide.node(~K: Data, ~eq: K -> K -> Bool, m: Maybe<&2, List<&2, K>>, stale: Bool, +st: List<&2, Entry<K>>) -> Action:
  match m:
    case None{}:
      Mark{Skipped{}}
    case Some{ds}:
      decide.ready(ready(~K, ~eq, ds, st), stale)

def decide.seen(~K: Data, ~eq: K -> K -> Bool, seen: Bool, +g: List<&2, Node<K>>, +stale: List<&2, K>, +st: List<&2, Entry<K>>, +x: K) -> Action:
  match seen:
    case True{}:
      Pass{}
    case False{}:
      decide.node(~K, ~eq, deps(~K, ~eq, g, x), member(~K, ~eq, stale, x), st)

# What to do with x: run it, mark it without a run, or pass it.
def decide(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +stale: List<&2, K>, +st: List<&2, Entry<K>>, +x: K) -> Action:
  decide.seen(~K, ~eq, Maybe.is_some(&2, Status, status(~K, ~eq, st, x)), g, stale, st, x)

def outcome(rs: List<&2, Bool>) -> Status:
  match rs:
    case Con{True{}, t}:
      Built{}
    case _:
      Failed{}

# The status that action a records; a Run takes its result from the head of rs.
def Action.status(a: Action, rs: List<&2, Bool>) -> Maybe<&2, Status>:
  match a:
    case Run{}:
      Some{outcome(rs)}
    case Mark{s}:
      Some{s}
    case Pass{}:
      None{}

def record(-K: Data, m: Maybe<&2, Status>, st: List<&2, Entry<K>>, x: K) -> List<&2, Entry<K>>:
  match m:
    case None{}:
      st
    case Some{s}:
      Entry{x, s} <> st

def step(-K: Data, a: Action, st: List<&2, Entry<K>>, x: K, rs: List<&2, Bool>) -> List<&2, Entry<K>>:
  record(K, Action.status(a, rs), st, x)

def step.rest(a: Action, rs: List<&2, Bool>) -> List<&2, Bool>:
  match a:
    case Run{}:
      List.tail(&2, Bool, rs)
    case _:
      rs

# The model of a run: rs holds the result of each command, in order. Statuses are newest first.
def exec(
  ~K: Data, ~eq: K -> K -> Bool, p: List<&2, K>, +g: List<&2, Node<K>>, +stale: List<&2, K>,
  +st: List<&2, Entry<K>>, +rs: List<&2, Bool>
) -> List<&2, Entry<K>>:
  match p:
    case Nil{}:
      st
    case Con{+x, t}:
      +a = decide(~K, ~eq, g, stale, st, x)
      exec(~K, ~eq, t, g, stale, step(K, a, st, x, rs), step.rest(a, rs))

def keys(-K: Data, st: List<&2, Entry<K>>) -> List<&2, K>:
  match st:
    case Nil{}:
      Nil{}
    case Con{Entry{x, s}, t}:
      x <> keys(K, t)

# Parallel execution
# ------------------

# a <= b.
def le(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _:
      True{}
    case 1n+p 0n:
      False{}
    case 1n+p 1n+q:
      le(p, q)

# The statuses so far, the nodes whose commands run now, and every node started, latest first.
type Pool<-K: Data> is Data:
  Pool{st: List<&2, Entry<K>>, running: List<&2, K>, log: List<&2, K>}

# A command finished: its node, and whether it exited 0.
type Fin<-K: Data> is Data:
  Fin{node: K, ok: Bool}

type Step is Data:
  # The node has a status or is running.
  PSkip{}
  # Record this status without a run.
  PMark{status: Status}
  # Start the command.
  PStart{}
  # Wait for a running command to finish: a prerequisite runs, or every slot is busy.
  PWait{}

# xs without the nodes eq to y.
def drop(~K: Data, ~eq: K -> K -> Bool, xs: List<&2, K>, +y: K) -> List<&2, K>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+z, t}:
      invalidate.if(K, Bool.not(eq(y, z)), z, drop(~K, ~eq, t, y))

def Fin.status(ok: Bool) -> Status:
  match ok:
    case True{}:
      Built{}
    case False{}:
      Failed{}

def finish.if(-K: Data, run: Bool, +y: K, ok: Bool, st: List<&2, Entry<K>>, running: List<&2, K>, dropped: List<&2, K>, log: List<&2, K>) -> Pool<K>:
  match run:
    case True{}:
      Pool{Entry{y, Fin.status(ok)} <> st, dropped, log}
    case False{}:
      Pool{st, running, log}

# The pool after e; a finish for a node that does not run changes nothing.
def finish(~K: Data, ~eq: K -> K -> Bool, pool: Pool<K>, e: Fin<K>) -> Pool<K>:
  match pool e:
    case Pool{st, +running, log} Fin{+y, ok}:
      finish.if(K, member(~K, ~eq, running, y), y, ok, st, running, drop(~K, ~eq, running, y), log)

def decide.par.room(room: Bool) -> Step:
  match room:
    case True{}:
      PStart{}
    case False{}:
      PWait{}

def decide.par.go(go: Bool, stale: Bool, room: Bool) -> Step:
  match go:
    case False{}:
      PMark{Skipped{}}
    case True{}:
      match stale:
        case False{}:
          PMark{Fresh{}}
        case True{}:
          decide.par.room(room)

def decide.par.wait(busy: Bool, go: Bool, stale: Bool, room: Bool) -> Step:
  match busy:
    case True{}:
      PWait{}
    case False{}:
      decide.par.go(go, stale, room)

def decide.par.node(~K: Data, ~eq: K -> K -> Bool, m: Maybe<&2, List<&2, K>>, +st: List<&2, Entry<K>>, +running: List<&2, K>, stale: Bool, room: Bool) -> Step:
  match m:
    case None{}:
      PMark{Skipped{}}
    case Some{+ds}:
      decide.par.wait(any_in(~K, ~eq, ds, running), ready(~K, ~eq, ds, st), stale, room)

def decide.par.seen(~K: Data, ~eq: K -> K -> Bool, seen: Bool, +g: List<&2, Node<K>>, +stale: List<&2, K>, +limit: Nat, +st: List<&2, Entry<K>>, +running: List<&2, K>, +x: K) -> Step:
  match seen:
    case True{}:
      PSkip{}
    case False{}:
      decide.par.node(~K, ~eq, deps(~K, ~eq, g, x), st, running, member(~K, ~eq, stale, x),
        le(1n+List.length(&2, K, running), limit))

# What to do with x in a parallel run.
def decide.par(~K: Data, ~eq: K -> K -> Bool, +g: List<&2, Node<K>>, +stale: List<&2, K>, +limit: Nat, pool: Pool<K>, +x: K) -> Step:
  match pool:
    case Pool{+st, +running, log}:
      decide.par.seen(~K, ~eq, Bool.or(Maybe.is_some(&2, Status, status(~K, ~eq, st, x)), member(~K, ~eq, running, x)), g, stale, limit, st, running, x)

def apply(-K: Data, a: Step, pool: Pool<K>, +x: K) -> Pool<K>:
  match a:
    case PMark{s}:
      match pool:
        case Pool{st, running, log}:
          Pool{Entry{x, s} <> st, running, log}
    case PStart{}:
      match pool:
        case Pool{st, running, log}:
          Pool{st, x <> running, x <> log}
    case _:
      pool

def par.at(-R: Type, a: Step, wait: Unit -> R, go: Unit -> R) -> R:
  match a:
    case PWait{}:
      wait(Unit{})
    case _:
      go(Unit{})

# The model of a parallel run. Nodes start in plan order, up to limit at once; es holds the finishes, in the order they arrive.
# A node that must wait takes the next finish; the run stops when it must wait and no finish is left.
def par(
  ~K: Data, ~eq: K -> K -> Bool, es: List<&2, Fin<K>>, p: List<&2, K>, +g: List<&2, Node<K>>, +stale: List<&2, K>, +limit: Nat, +pool: Pool<K>
) -> Pool<K>:
  match es:
    case Nil{}:
      match p:
        case Nil{}:
          pool
        case Con{+x, +t}:
          +a = decide.par(~K, ~eq, g, stale, limit, pool, x)
          par.at(Pool<K>, a, u => pool, u => par(~K, ~eq, Nil{}, t, g, stale, limit, apply(K, a, pool, x)))
    case Con{+e, +r}:
      match p:
        case Nil{}:
          par(~K, ~eq, r, Nil{}, g, stale, limit, finish(~K, ~eq, pool, e))
        case Con{+x, +t}:
          +a = decide.par(~K, ~eq, g, stale, limit, pool, x)
          par.at(Pool<K>, a,
            u => par(~K, ~eq, r, x <> t, g, stale, limit, finish(~K, ~eq, pool, e)),
            u => par(~K, ~eq, e <> r, t, g, stale, limit, apply(K, a, pool, x)))

# Indexed parallel execution
# --------------------------
# The same run with the statuses, the graph, and the stale set in ordered maps under cmp.
# running stays a list: it holds at most limit nodes.

# The status of each node; the newest entry wins, as status does.
def sidx(~K: Data, ~cmp: K -> K -> Cmp, st: List<&2, Entry<K>>) -> OMap.OMap<K, Status>:
  match st:
    case Nil{}:
      OMap.OMap.new(K, Status)
    case Con{Entry{+x, +s}, t}:
      OMap.OMap.put(~K, ~Status, ~cmp, sidx(~K, ~cmp, t), x, s)

# A pool and the index of its statuses.
type FPool<-K: Data> is Data:
  FPool{pool: Pool<K>, si: OMap.OMap<K, Status>}

def lift(~K: Data, ~cmp: K -> K -> Cmp, pool: Pool<K>) -> FPool<K>:
  match pool:
    case Pool{+st, running, log}:
      FPool{Pool{st, running, log}, sidx(~K, ~cmp, st)}

def status.fast(~K: Data, ~cmp: K -> K -> Cmp, +si: OMap.OMap<K, Status>, +k: K) -> Maybe<&2, Status>:
  OMap.OMap.get(~K, ~Status, ~cmp, si, k)

def ready.fast(~K: Data, ~cmp: K -> K -> Cmp, ds: List<&2, K>, +si: OMap.OMap<K, Status>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, t}:
      Bool.and(ok.at(status.fast(~K, ~cmp, si, d)), ready.fast(~K, ~cmp, t, si))

# Don't probe the status and stale indexes for a node that must wait.
def decide.par.busy.fast(~K: Data, ~cmp: K -> K -> Cmp, busy: Bool, ds: List<&2, K>, si: OMap.OMap<K, Status>, stalei: OMap.OSet(K), x: K, room: Bool) -> Step:
  match busy:
    case True{}:
      PWait{}
    case False{}:
      decide.par.go(ready.fast(~K, ~cmp, ds, si), OMap.OSet.has(~K, ~cmp, stalei, x), room)

def decide.par.node.fast(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, m: Maybe<&2, List<&2, K>>, si: OMap.OMap<K, Status>, running: List<&2, K>, stalei: OMap.OSet(K), x: K, room: Bool) -> Step:
  match m:
    case None{}:
      PMark{Skipped{}}
    case Some{+ds}:
      decide.par.busy.fast(~K, ~cmp, any_in(~K, ~eq, ds, running), ds, si, stalei, x, room)

def decide.par.seen.fast(
  ~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, seen: Bool, +gi: GraphIndex(K), +stalei: OMap.OSet(K), +limit: Nat,
  +si: OMap.OMap<K, Status>, +running: List<&2, K>, +x: K
) -> Step:
  match seen:
    case True{}:
      PSkip{}
    case False{}:
      decide.par.node.fast(~K, ~eq, ~cmp, links(K, lookup(~K, ~cmp, gi, x)), si, running, stalei, x,
        le(1n+List.length(&2, K, running), limit))

def decide.par.fast(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, +gi: GraphIndex(K), +stalei: OMap.OSet(K), +limit: Nat, fp: FPool<K>, +x: K) -> Step:
  match fp:
    case FPool{Pool{st, +running, log}, +si}:
      decide.par.seen.fast(~K, ~eq, ~cmp, Bool.or(Maybe.is_some(&2, Status, status.fast(~K, ~cmp, si, x)), member(~K, ~eq, running, x)), gi, stalei, limit, si, running, x)

def apply.si(~K: Data, ~cmp: K -> K -> Cmp, a: Step, si: OMap.OMap<K, Status>, +x: K) -> OMap.OMap<K, Status>:
  match a:
    case PMark{s}:
      OMap.OMap.put(~K, ~Status, ~cmp, si, x, s)
    case _:
      si

def apply.fast(~K: Data, ~cmp: K -> K -> Cmp, +a: Step, fp: FPool<K>, +x: K) -> FPool<K>:
  match fp:
    case FPool{pool, si}:
      FPool{apply(K, a, pool, x), apply.si(~K, ~cmp, a, si, x)}

def finish.si(~K: Data, ~cmp: K -> K -> Cmp, run: Bool, si: OMap.OMap<K, Status>, +y: K, ok: Bool) -> OMap.OMap<K, Status>:
  match run:
    case True{}:
      OMap.OMap.put(~K, ~Status, ~cmp, si, y, Fin.status(ok))
    case False{}:
      si

def finish.fast(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, fp: FPool<K>, e: Fin<K>) -> FPool<K>:
  match fp e:
    case FPool{Pool{st, +running, log}, si} Fin{+y, +ok}:
      +run = member(~K, ~eq, running, y)
      FPool{finish.if(K, run, y, ok, st, running, drop(~K, ~eq, running, y), log), finish.si(~K, ~cmp, run, si, y, ok)}

def par.next(~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, p: List<&2, K>, gi: GraphIndex(K), stalei: OMap.OSet(K), limit: Nat, fp: FPool<K>) -> Step:
  match p:
    case Nil{}:
      PWait{}
    case Con{x, t}:
      decide.par.fast(~K, ~eq, ~cmp, gi, stalei, limit, fp, x)

def par.loop(
  ~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, es: List<&2, Fin<K>>, p: List<&2, K>, a: Step,
  +gi: GraphIndex(K), +stalei: OMap.OSet(K), +limit: Nat, fp: FPool<K>
) -> FPool<K>:
  match es:
    case Nil{}:
      match p:
        case Nil{}:
          fp
        case Con{x, +t}:
          match a:
            case PWait{}:
              fp
            case _:
              +pool = apply.fast(~K, ~cmp, a, fp, x)
              par.loop(~K, ~eq, ~cmp, Nil{}, t, par.next(~K, ~eq, ~cmp, t, gi, stalei, limit, pool), gi, stalei, limit, pool)
    case Con{e, r}:
      match p:
        case Nil{}:
          par.loop(~K, ~eq, ~cmp, r, Nil{}, PWait{}, gi, stalei, limit, finish.fast(~K, ~eq, ~cmp, fp, e))
        case Con{+x, +t}:
          match a:
            case PWait{}:
              +pool = finish.fast(~K, ~eq, ~cmp, fp, e)
              par.loop(~K, ~eq, ~cmp, r, x <> t, decide.par.fast(~K, ~eq, ~cmp, gi, stalei, limit, pool, x), gi, stalei, limit, pool)
            case _:
              +pool = apply.fast(~K, ~cmp, a, fp, x)
              par.loop(~K, ~eq, ~cmp, e <> r, t, par.next(~K, ~eq, ~cmp, t, gi, stalei, limit, pool), gi, stalei, limit, pool)

# par, in O(n log n) comparisons when cmp is a total order whose EQ agrees with eq.
def par.fast(
  ~K: Data, ~eq: K -> K -> Bool, ~cmp: K -> K -> Cmp, es: List<&2, Fin<K>>, +p: List<&2, K>, +gi: GraphIndex(K),
  +stalei: OMap.OSet(K), +limit: Nat, +fp: FPool<K>
) -> FPool<K>:
  par.loop(~K, ~eq, ~cmp, es, p, par.next(~K, ~eq, ~cmp, p, gi, stalei, limit, fp), gi, stalei, limit, fp)
