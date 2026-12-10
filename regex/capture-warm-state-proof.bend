import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-buffer-proof.bend as Buffer
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-fill-proof.bend as Fill
import ./capture-learn-proof.bend as Learn
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./capture-warm-buffer-proof.bend as Warm
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ../bits/field-proof.bend as Field
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def status(+st: R.Vm, -ar: R.Ar, -q: R.Qst, +min: Nat, exact: {q == R.qa.status(ar) : R.Qst},
    ready: Warm.OfVm(ar, st, min)) -> Entry.loaded(st, ar, q, min):
  R.Vm{xs, best} = st
  %Equal.sym(R.Qst, q, R.qa.status(ar), exact) : Entry.loaded(R.Vm{xs, best}, ar, _, min)
  Reset.status.checked(ar, xs, best, min, ready)

def output.status(lr: R.Lr, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +j: U32, +dc: R.Dc, +dst: U32,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +cap: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Entry.status(Hit.output(lr, a, tab, ix, n, j, dc, dst, old, spare, xs, best, cap, init, start)) ==
      R.qa.status(Buffer.cached.result(lr, Ar.filled(xs, old, 0), spare, xs, cap, best, init, j, start, R.Dc.char(dc))) : R.Qst}:
  {==}

def After(+rows: T.Tree<R.Sk>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32, -got: R.Qa, -a: Array<U32>, -t: Array<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> Type:
  +st = {R.Vm{xs, best} : R.Vm}
  +lr = Round.real.learn(env, st, c)
  +next = R.Dc.char(dc)
  +cap = U32.shln(1, d)
  (&dst: U32 ->
    {got == Hit.output(lr, a, t, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start) : R.Qa} &
    Cache.Target(rows, n, env, T.read(R.Sk, rows, row), c, dst) &
    Entry.loaded(Learn.replay.lr(lr, st, init, j, start, next), Buffer.cached.result(lr, Ar.filled(xs, base, 0), spare, xs, cap, best, init, j, start, next),
      Entry.status(got), L.pow2(d)))

def cache.cap(env: Cache.Machine, -t: Array<R.Tr>, +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool,
    -a: Array<U32>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32, +j: U32, +dc: R.Dc, -ar: R.Ar,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32, +other: U32) ->
    {Hit.use(env, (t, R.Tr{actual, hit, ops, fresh}), a, ix, n, row, c, j, dc, ar, init, start, cap) ==
      Hit.use(env, (t, R.Tr{actual, hit, ops, fresh}), a, ix, n, row, c, j, dc, ar, init, start, other) : R.Qa}:
  Cache.Machine{_, _, _, _} = env
  {==}

def normal(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32,
    +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, -a: Array<U32>, +ix: R.Trie<List<&2, R.Ix>>,
    +j: U32, +dc: R.Dc, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +count: U32, +d: Nat, +cacheCap: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    size: {U32.to_nat(count) == Same.count(xs) : Nat}, +hd: N.lt(d, 32n), +shape: A.Shape(R.Th, d, base), ss: A.Shape(R.Th, d, spare),
    room: N.le(Same.count(xs), L.pow2(d)), code: Hit.Code(env), +named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.Tr{actual, hit, ops, fresh}) : Array<R.Tr> & R.Tr},
    +known: Cache.Entry(R.Tr{actual, hit, ops, fresh}, rows, n, env, row, c), reserve: Capacity.Fits(R.Tr{actual, hit, ops, fresh}, L.pow2(d))) ->
    After(rows, n, env, row, c, Hit.use(env, Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)), a, ix, n, row, c, j, dc,
      Buffer.loaded(base, spare, count, U32.shln(1, d), R.Vm{xs, best}), init, start, cacheCap),
      a, T.reify(R.Tr, tab), ix, j, dc, base, spare, xs, best, d, init, start):
  (_, (+dst, (+exact, target))) = known
  +key = T.read(R.Sk, rows, row)
  +st = {R.Vm{xs, best} : R.Vm}
  +lr = Round.real.learn(env, st, c)
  +next = R.Dc.char(dc)
  +cap = U32.shln(1, d)
  +tr = {R.Tr{actual, hit, ops, fresh} : R.Tr}
  -t = T.reify(R.Tr, tab)
  -ar = Buffer.loaded(base, spare, count, cap, st)
  -want = Hit.output(lr, a, t, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start)
  -got = Hit.use(env, (t, tr), a, ix, n, row, c, j, dc, ar, init, start, cacheCap)
  +equal = Equal.trans(R.Qa, got, Hit.use(env, (t, tr), a, ix, n, row, c, j, dc, ar, init, start, cap), want,
    cache.cap(env, t, actual, hit, ops, fresh, a, ix, n, row, c, j, dc, ar, init, start, cacheCap, cap),
    Hit.warm(xs, best, env, key, row, c, dst, actual, hit, ops, fresh, a, t, ix, n, j, dc, base, spare, count, cap, d,
      init, start, size, hd, Field.pow2_lt(d, 32n, hd), shape, room, code, named, exact))
  +outs = Capacity.replay(env, st, key, row, c, dst, actual, hit, ops, fresh, L.pow2(d), named, exact, reserve)
  -model = Buffer.cached.result(lr, Ar.filled(xs, base, 0), spare, xs, cap, best, init, j, start, next)
  %Equal.sym(Array<R.Tr> & R.Tr, Array.get(R.Tr, t, Col.offset(row, c)), (t, tr), rd) :
    After(rows, n, env, row, c, Hit.use(env, _, a, ix, n, row, c, j, dc, ar, init, start, cacheCap), a, t, ix, j, dc, base, spare, xs, best, d, init, start)
  (dst, (equal, (target, status(Learn.replay.lr(lr, st, init, j, start, next), model, Entry.status(got), L.pow2(d),
    Equal.trans(R.Qst, Entry.status(got), Entry.status(want), R.qa.status(model),
      Equal.cong(R.Qa, R.Qst, q => Entry.status(q), got, want, equal),
      output.status(lr, a, t, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start)),
    Warm.result(lr, xs, best, init, j, start, next, Ar.filled(xs, base, 0), spare, d, hd, Fill.filled.shape(xs, d, base, 0, shape), ss, outs)))))

# A hit gets its replay bound from the same certified cell the affine read
# returns, rather than imposing a new bound at each replay.
def read(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +env: Cache.Machine, +hist: Cache.History, +row: U32, +c: U32,
    +td: Nat, +d: Nat, +dep: N.lt(Nat.add(td, 7n), 32n), +fit: N.lt(U32.to_nat(row), L.pow2(td)), +ascii: N.lt(U32.to_nat(c), 128n),
    +sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, td, env), reserve: Capacity.Reserves(hist, env, L.pow2(d))) ->
    {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), T.read(R.Tr, tab, Col.offset(row, c))) : Array<R.Tr> & R.Tr} &
    Cache.read(rows, n, tab, env, row, c) &
    Capacity.Fits(T.read(R.Tr, tab, Col.offset(row, c)), L.pow2(d)):
  +s = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +i = Col.offset(row, c)
  +tr = T.read(R.Tr, tab, i)
  -t = T.reify(R.Tr, tab)
  cells = Cache.points(hist, s, td, env, dep, sound)
  (Equal.sym(Array<R.Tr> & R.Tr, (t, tr), Array.get(R.Tr, t, i), T.tree_get(R.Tr, tab, i)),
    (cells(row, c, fit, ascii), Capacity.lookup(hist, s, td, env, i, L.pow2(d), dep, Col.offset.fit(row, c, td, dep, fit, ascii), sound, reserve)))
