import Base
import ./regex.bend as R
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-identity-proof.bend as Identity
import ./capture-learn-proof.bend as Learn
import ./dfa-column-proof.bend as Col
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def frame(r: R.Rq) -> Array<U32> & (R.Ik & (U32 & R.Dc)):
  R.Rq{a, _, keys, n, id, j, dc, _, _} = r
  (a, (R.Ik{keys, n, id}, (j, dc)))

def store.frame(lr: R.Lr, +ik: R.Ik, -a: Array<U32>, -tab: Array<R.Tr>, +idx: U32, +row: U32,
    +j: U32, +dc: R.Dc, st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {frame(Identity.store(lr, ik, a, tab, idx, row, j, dc, st, init, start)) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))}:
  R.Lr{_, _, _, _} = lr
  R.Ik{_, _, _} = ik
  R.Vm{_, _} = st
  {==}

def learned.frame(+lr: R.Lr, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +cap: U32, +idx: U32, +row: U32, +j: U32, +dc: R.Dc, +st: R.Vm,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {frame(R.rq.learn(lr, a, tab, ix, n, idx, row, j, dc, st, init, start, cap)) ==
      (a, (R.intern(ix, n, cap, Learn.key(lr)), (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))}:
  %Equal.sym(R.Rq, R.rq.learn(lr, a, tab, ix, n, idx, row, j, dc, st, init, start, cap),
    Identity.store(lr, R.intern(ix, n, cap, Learn.key(lr)), a, tab, idx, row, j, dc, st, init, start),
    Round.rq.store(lr, a, tab, ix, n, cap, idx, row, j, dc, st, init, start)) :
    {frame(_) == (a, (R.intern(ix, n, cap, Learn.key(lr)), (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))}
  store.frame(lr, R.intern(ix, n, cap, Learn.key(lr)), a, tab, idx, row, j, dc, st, init, start)

def Physical(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32,
    +env: Cache.Machine, +row: U32, +c: U32, -r: R.Rq, -a: Array<U32>, +j: U32, +dc: R.Dc) -> Type:
  &ik: R.Ik -> {frame(r) == (a, (ik, (j, dc))) : Array<U32> & (R.Ik & (U32 & R.Dc))} &
    Round.Replaced(Cache.Snapshot{rows, tab, n}, hist, d, cap, env, row, c, ik, r)

def real.key(env: Cache.Machine, +st: R.Vm, +c: U32) ->
    {Round.real.learn(env, st, c) == Cache.learned(env, R.vm.key(st), c) : R.Lr}:
  Cache.Machine{prog, fuel, slots, any} = env
  Learn.learn.key(st, c, prog, fuel, slots, any)

def physical(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +d: Nat, +cap: U32,
    +env: Cache.Machine, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, -a: Array<U32>, +j: U32, +dc: R.Dc,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, dep: N.lt(d, 32n), +capFit: N.le(U32.to_nat(cap), L.pow2(d)),
    +rowEq: {(Col.offset(row, c) / 128 : U32) == row : U32}, ascii: N.lt(U32.to_nat(c), 128n),
    live: N.lt(U32.to_nat(row), U32.to_nat(n)), +named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    before: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, d, cap, ix, env)) ->
    Physical(rows, tab, n, hist, d, cap, env, row, c,
      Cold.learner(env, R.Vm{xs, best}, a, T.reify(R.Tr, tab), ix, n, cap, Col.offset(row, c), j, dc, c, init, start), a, j, dc):
  +st = {R.Vm{xs, best} : R.Vm}
  +lr = Round.real.learn(env, st, c)
  +key = T.read(R.Sk, rows, row)
  +spec = Cache.learned(env, key, c)
  +idx = Col.offset(row, c)
  -t = T.reify(R.Tr, tab)
  -got = R.rq.learn(lr, a, t, ix, n, idx, row, j, dc, st, init, start, cap)
  +ik = R.intern(ix, n, cap, Learn.key(spec))
  +e = Equal.trans(R.Lr, lr, Cache.learned(env, R.vm.key(st), c), spec, real.key(env, st, c), Round.learned.key(env, st, key, c, named))
  +actual = R.intern(ix, n, cap, Learn.key(lr))
  +meta = Equal.trans(Array<U32> & (R.Ik & (U32 & R.Dc)), frame(got), (a, (actual, (j, dc))), (a, (ik, (j, dc))),
    learned.frame(lr, a, t, ix, n, cap, idx, row, j, dc, st, init, start),
    Equal.cong(R.Lr, Array<U32> & (R.Ik & (U32 & R.Dc)), v => (a, (R.intern(ix, n, cap, Learn.key(v)), (j, dc))), lr, spec, e))
  %Equal.sym(U32, (idx / 128 : U32), row, rowEq) : Physical(rows, tab, n, hist, d, cap, env, row, c,
    R.rq.learn(lr, a, t, ix, n, idx, _, j, dc, st, init, start, cap), a, j, dc)
  (ik, (meta, Round.learned(rows, tab, n, hist, d, cap, env, ix, row, c, a, j, dc, xs, best, init, start, dep, capFit, ascii, live, named, before)))

