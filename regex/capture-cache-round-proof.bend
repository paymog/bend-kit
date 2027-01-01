import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-table-proof.bend as Cache
import ./capture-identity-proof.bend as Identity
import ./capture-learn-proof.bend as Capture
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as Keys
import ./dfa-column-proof.bend as Col
import ./dfa-count-proof.bend as Count
import ./dfa-learn-proof.bend as Learn
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Ready(s: Cache.Snapshot, +h: Cache.History, +d: Nat, +cap: U32, +ix: R.Trie<List<&2, R.Ix>>, +env: Cache.Machine) -> Data:
  Cache.Snapshot{+a, +tab, +n} = s
  +Sigma<A.Shape(R.Sk, d, a), _ => +Sigma<A.Shape(R.Tr, Nat.add(d, 7n), tab), _ =>
    +Sigma<Keys.Keys(a, U32.to_nat(n), ix), _ => +Sigma<N.le(U32.to_nat(n), U32.to_nat(cap)), _ =>
      Cache.Sound(h, Cache.Snapshot{a, tab, n}, d, env)>>>>

def empty(+d: Nat, +cap: U32, +env: Cache.Machine) ->
    Ready(Cache.Snapshot{A.fill(R.Sk, d, R.Sk{Nil{}, False{}}), A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), 0}, Cache.Cold{}, d, cap, R.TTip{}, env):
  (A.fill.shape(R.Sk, d, R.Sk{Nil{}, False{}}), (A.fill.shape(R.Tr, Nat.add(d, 7n), R.TrNo{}),
    (Unit{}, (N.zero_le(U32.to_nat(cap)), {==}))))

def Replaced(+s: Cache.Snapshot, +h: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, +ik: R.Ik, -got: R.Rq) -> Type:
  Cache.Snapshot{+a, +tab, +n} = s
  (&b: T.Tree<R.Sk> ->
    {Cell.table(got) == T.reify(R.Tr, Cache.replaced(tab, a, env, row, c, R.ik.id(ik))) : Array<R.Tr>} &
    Ready(Cache.Snapshot{b, Cache.replaced(tab, a, env, row, c, R.ik.id(ik)), R.ik.n(ik)},
      Cache.Wrote{h, Cache.Snapshot{a, tab, n}, row, c, R.ik.id(ik)}, d, cap, R.ik.keys(ik), env) &
    Cache.Target(b, R.ik.n(ik), env, T.read(R.Sk, a, row), c, R.ik.id(ik)))

def pack(+a: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +h: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, +ik: R.Ik, -got: R.Rq, +shape: A.Shape(R.Tr, Nat.add(d, 7n), tab),
    fit: N.lt(U32.to_nat(row), L.pow2(d)), ascii: N.lt(U32.to_nat(c), 128n), live: N.lt(U32.to_nat(row), U32.to_nat(n)),
    sound: Cache.Sound(h, Cache.Snapshot{a, tab, n}, d, env), counts: Count.Count(n, R.ik.n(ik), cap),
    changed: Learn.StateChange(a, d, n, Capture.key(Cache.learned(env, T.read(R.Sk, a, row), c)), ik),
    stored: {Cell.table(got) == Array.set(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c), Cache.value(env, T.read(R.Sk, a, row), row, c, R.ik.id(ik))) : Array<R.Tr>}) ->
    Replaced(Cache.Snapshot{a, tab, n}, h, d, cap, env, row, c, ik, got):
  (+grow, bound) = counts
  (+b, _, bshape, keys, +next, frame) = changed
  +tr = Cache.value(env, T.read(R.Sk, a, row), row, c, R.ik.id(ik))
  +idx = Col.offset(row, c)
  update = Equal.trans(Array<R.Tr>, Cell.table(got), Array.set(R.Tr, T.reify(R.Tr, tab), idx, tr), T.reify(R.Tr, A.put(R.Tr, tab, idx, tr)), stored,
    Equal.sym(Array<R.Tr>, T.reify(R.Tr, A.put(R.Tr, tab, idx, tr)), Array.set(R.Tr, T.reify(R.Tr, tab), idx, tr), A.put.bridge(R.Tr, tab, idx, tr)))
  +after = Cache.replaced(tab, a, env, row, c, R.ik.id(ik))
  cert : Cache.Written(Cache.Snapshot{a, tab, n}, Cache.Snapshot{b, after, R.ik.n(ik)}, d, env, row, c, R.ik.id(ik)) =
    ({==}, (shape, (fit, (ascii, (live, next)))))
  (b, (update, ((bshape, (A.put.shape(R.Tr, Nat.add(d, 7n), tab, idx, tr, shape),
    (keys, (bound, (sound, ((grow, frame), cert)))))), next)))

def store(+a: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +h: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +row: U32, +c: U32, +ik: R.Ik, -buf: Array<U32>, +j: U32, +dc: R.Dc,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +shape: A.Shape(R.Tr, Nat.add(d, 7n), tab),
    fit: N.lt(U32.to_nat(row), L.pow2(d)), ascii: N.lt(U32.to_nat(c), 128n), live: N.lt(U32.to_nat(row), U32.to_nat(n)),
    sound: Cache.Sound(h, Cache.Snapshot{a, tab, n}, d, env), counts: Count.Count(n, R.ik.n(ik), cap),
    changed: Learn.StateChange(a, d, n, Capture.key(Cache.learned(env, T.read(R.Sk, a, row), c)), ik),
    named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, a, row) : R.Sk}) ->
    Replaced(Cache.Snapshot{a, tab, n}, h, d, cap, env, row, c, ik,
      Identity.store(Cache.learned(env, T.read(R.Sk, a, row), c), ik, buf, T.reify(R.Tr, tab), Col.offset(row, c), row, j, dc, R.Vm{xs, best}, init, start)):
  R.Ik{+keys, +m, +dst} = ik
  +ik0 = {R.Ik{keys, m, dst} : R.Ik}
  +lr = Cache.learned(env, T.read(R.Sk, a, row), c)
  +idx = Col.offset(row, c)
  -got = Identity.store(lr, ik0, buf, T.reify(R.Tr, tab), idx, row, j, dc, R.Vm{xs, best}, init, start)
  eq : {Cell.table(got) == Array.set(R.Tr, T.reify(R.Tr, tab), idx, Cache.value(env, T.read(R.Sk, a, row), row, c, dst)) : Array<R.Tr>} =
    (%named : {Cell.table(got) == Array.set(R.Tr, T.reify(R.Tr, tab), idx, Cell.entry.of(lr, _, row, dst)) : Array<R.Tr>};
      Cell.store.entry(lr, xs, best, buf, T.reify(R.Tr, tab), keys, m, idx, row, dst, j, dc, init, start))
  pack(a, tab, n, h, d, cap, env, row, c, ik0, got, shape, fit, ascii, live, sound, counts, changed, eq)

def learned.key(env: Cache.Machine, +st: R.Vm, +k: R.Sk, +c: U32, named: {R.vm.key(st) == k : R.Sk}) ->
    {Cache.learned(env, R.vm.key(st), c) == Cache.learned(env, k, c) : R.Lr}:
  Equal.cong(R.Sk, R.Lr, sk => Cache.learned(env, sk, c), R.vm.key(st), k, named)

def rq.store(lr: R.Lr, -buf: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +idx: U32, +row: U32, +j: U32, +dc: R.Dc, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {R.rq.learn(lr, buf, tab, ix, n, idx, row, j, dc, st, init, start, cap) ==
      Identity.store(lr, R.intern(ix, n, cap, Capture.key(lr)), buf, tab, idx, row, j, dc, st, init, start) : R.Rq}:
  R.Lr{_, _, _, _} = lr
  {==}

def real.learn(env: Cache.Machine, st: R.Vm, +c: U32) -> R.Lr:
  Cache.Machine{prog, fuel, slots, any} = env
  R.learn(st, c, prog, fuel, slots, any)

# The real learner inters the target and writes the cell certified by the
# table history. The row model is proof-only; rq.learn uses only its trie.
def learned(+a: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +h: Cache.History, +d: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, -buf: Array<U32>, +j: U32, +dc: R.Dc,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, dep: N.lt(d, 32n), +cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    ascii: N.lt(U32.to_nat(c), 128n), +live: N.lt(U32.to_nat(row), U32.to_nat(n)),
    +named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, a, row) : R.Sk},
    before: Ready(Cache.Snapshot{a, tab, n}, h, d, cap, ix, env)) ->
    Replaced(Cache.Snapshot{a, tab, n}, h, d, cap, env, row, c, R.intern(ix, n, cap, Capture.key(Cache.learned(env, T.read(R.Sk, a, row), c))),
      R.rq.learn(real.learn(env, R.Vm{xs, best}, c), buf, T.reify(R.Tr, tab), ix, n, Col.offset(row, c), row, j, dc, R.Vm{xs, best}, init, start, cap)):
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  (sa, (ta, (index, (+count, sound)))) = before
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +st = {R.Vm{xs, best} : R.Vm}
  +key = T.read(R.Sk, a, row)
  +lr0 = R.learn(st, c, prog, fuel, slots, any)
  +lr = Cache.learned(e, key, c)
  +ik = R.intern(ix, n, cap, Capture.key(lr))
  +idx = Col.offset(row, c)
  -t = T.reify(R.Tr, tab)
  +agrees = Equal.trans(R.Lr, lr0, Cache.learned(e, R.vm.key(st), c), lr,
    Capture.learn.key(st, c, prog, fuel, slots, any), learned.key(e, st, key, c, named))
  %Equal.sym(R.Lr, lr0, lr, agrees) : Replaced(Cache.Snapshot{a, tab, n}, h, d, cap, e, row, c, ik,
    R.rq.learn(_, buf, t, ix, n, idx, row, j, dc, st, init, start, cap))
  %Equal.sym(R.Rq, R.rq.learn(lr, buf, t, ix, n, idx, row, j, dc, st, init, start, cap),
    Identity.store(lr, ik, buf, t, idx, row, j, dc, st, init, start), rq.store(lr, buf, t, ix, n, cap, idx, row, j, dc, st, init, start)) :
    Replaced(Cache.Snapshot{a, tab, n}, h, d, cap, e, row, c, ik, _)
  store(a, tab, n, h, d, cap, e, row, c, ik, buf, j, dc, xs, best, init, start, ta,
    N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(n), L.pow2(d), live,
      N.le_trans(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), count, cap.fit)), ascii, live, sound,
    Count.count(False{}, ix, n, Capture.key(lr), cap, count), Learn.change(False{}, a, d, n, cap, ix, Capture.key(lr), sa, dep, cap.fit, index), named)
