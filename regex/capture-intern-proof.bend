import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-state-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./dfa-count-proof.bend as Count
import ./dfa-array-proof.bend as A
import ./dfa-learn-proof.bend as Learn
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Retained(+s: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine, +ik: R.Ik, +key: R.Sk) -> Type:
  Cache.Snapshot{+rows, +tab, +n} = s
  (&b: T.Tree<R.Sk> -> Round.Ready(Cache.Snapshot{b, tab, R.ik.n(ik)}, Cache.Grew{hist, Cache.Snapshot{rows, tab, n}}, d, cap, R.ik.keys(ik), env) &
    Learn.LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)), key, R.ik.id(ik)))

def pack(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ik: R.Ik, +key: R.Sk, ta: A.Shape(R.Tr, Nat.add(d, 7n), tab), sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, d, env),
    counts: Count.Count(n, R.ik.n(ik), cap), changed: Learn.StateChange(rows, d, n, key, ik)) ->
    Retained(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, ik, key):
  (grow, bound) = counts
  (+b, _, shape, keys, live, frame) = changed
  ready : Round.Ready(Cache.Snapshot{b, tab, R.ik.n(ik)}, Cache.Grew{hist, Cache.Snapshot{rows, tab, n}}, d, cap, R.ik.keys(ik), env) =
    (shape, (ta, (keys, (bound, (sound, ((grow, frame), {==}))))))
  (b, (ready, live))

def intern(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, +k: R.Sk, dep: N.lt(d, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(d)),
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, d, cap, ix, env)) ->
    Retained(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, R.intern(ix, n, cap, k), k):
  (sa, (ta, (index, (+count, sound)))) = ready
  pack(rows, tab, n, hist, d, cap, env, R.intern(ix, n, cap, k), k, ta, sound,
    Count.count(False{}, ix, n, k, cap, count), Learn.change(False{}, rows, d, n, cap, ix, k, sa, dep, capFit, index))

def frame(ik: R.Ik, -a: Array<U32>, -t: Array<R.Tr>, +j: U32, +dc: R.Dc, +st: R.Vm) ->
    {Cold.frame(R.rq.ik(ik, a, t, j, dc, st)) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))} &
    {Cell.table(R.rq.ik(ik, a, t, j, dc, st)) == t : Array<R.Tr>} &
    {Entry.machine(R.rq.ik(ik, a, t, j, dc, st)) == st : R.Vm}:
  R.Ik{_, _, _} = ik
  ({==}, ({==}, {==}))

def EntryAt(+s: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine, +ik: R.Ik,
    -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm) -> Type:
  Cache.Snapshot{+rows, +tab, +n} = s
  {Cold.frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))} &
  {Cell.table(r) == T.reify(R.Tr, tab) : Array<R.Tr>} &
  {Entry.machine(r) == st : R.Vm} &
  Retained(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, ik, R.vm.key(st))

def attach(+s: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine, +ik: R.Ik,
    -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm, +t: T.Tree<R.Tr>,
    facts: {Cold.frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))} &
      {Cell.table(r) == T.reify(R.Tr, t) : Array<R.Tr>} & {Entry.machine(r) == st : R.Vm},
    retained: Retained(s, hist, d, cap, env, ik, R.vm.key(st))) ->
    {Cold.frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))} &
    {Cell.table(r) == T.reify(R.Tr, t) : Array<R.Tr>} & {Entry.machine(r) == st : R.Vm} &
    Retained(s, hist, d, cap, env, ik, R.vm.key(st)):
  (coords, (same, vm)) = facts
  (coords, (same, (vm, retained)))

def entry(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm, dep: N.lt(d, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(d)),
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, d, cap, ix, env)) ->
    EntryAt(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, R.intern(ix, n, cap, R.vm.key(st)),
      R.rq.of(R.Rb{a, j, dc, st}, T.reify(R.Tr, tab), ix, n, cap), a, j, dc, st):
  +k = R.vm.key(st)
  +ik = R.intern(ix, n, cap, k)
  +s = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  -t = T.reify(R.Tr, tab)
  attach(s, hist, d, cap, env, ik, R.rq.of(R.Rb{a, j, dc, st}, t, ix, n, cap), a, j, dc, st, tab, frame(ik, a, t, j, dc, st),
    intern(rows, tab, n, hist, d, cap, env, ix, k, dep, capFit, ready))

def Real(room: Bool, +s: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm) -> Type:
  match room s:
    case True{} Cache.Snapshot{rows, tab, n}:
      EntryAt(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, R.intern(ix, n, cap, R.vm.key(st)), r, a, j, dc, st)
    case False{} Cache.Snapshot{_, tab, n}:
      {r == R.Rq{a, T.reify(R.Tr, tab), ix, n, R.seed.id(), j, dc, st, False{}} : R.Rq}

# A non-replay round interns the actual new VM without writing a cell;
# the full-cache path never tries to intern it.
def real(room: Bool, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm, dep: N.lt(d, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(d)),
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, d, cap, ix, env)) ->
    Real(room, Cache.Snapshot{rows, tab, n}, hist, d, cap, env, ix, R.rq.real(room, a, T.reify(R.Tr, tab), ix, n, j, dc, st, cap), a, j, dc, st):
  match room:
    case True{}:
      entry(rows, tab, n, hist, d, cap, env, ix, a, j, dc, st, dep, capFit, ready)
    case False{}:
      {==}

def next(st: R.Vm, env: Cache.Machine, +c: U32, +j: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>) -> R.Vm:
  Cache.Machine{prog, fuel, _, any} = env
  R.run.step(st, prog, fuel, init, start, any, j, Chr{c}, R.Dc.char(dc))

def packed(env: Cache.Machine, st: R.Vm, ar: R.Ar, a: Array<U32>, tab: Array<R.Tr>, ix: R.Trie<List<&2, R.Ix>>, n: U32, cap: U32,
    j: U32, dc: R.Dc, c: U32, init: List<&2, Maybe<&2, U32>>, start: Maybe<&2, List<&2, R.Inst>>) -> R.Qa:
  Cache.Machine{prog, fuel, _, any} = env
  R.qa.real.vm((ar, st), (a, dc), j, tab, ix, n, c, prog, fuel, init, start, any, cap)

def real.vm(st: R.Vm, -ar: R.Ar, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +j: U32, +dc: R.Dc, +c: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {packed(env, st, ar, a, tab, ix, n, cap, j, dc, c, init, start) ==
      R.qa.from(R.rq.real(U32.is_lt(n, cap), a, tab, ix, n, j, dc, next(st, env, c, j, dc, init, start), cap), ar, init, cap) : R.Qa}:
  Cache.Machine{_, _, _, _} = env
  {==}
