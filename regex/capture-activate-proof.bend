import Base
import ./regex.bend as R
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-frontier-proof.bend as Frontier
import ./capture-idle-cache-proof.bend as Idle
import ./capture-intern-proof.bend as Intern
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Buffers(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +depth: Nat, +hist: Cache.History, +env: Cache.Machine) -> Data:
  +Sigma<N.lt(depth, 32n), _ => +Sigma<A.Shape(R.Th, depth, old), _ => +Sigma<A.Shape(R.Th, depth, spare), _ => Capacity.Reserves(hist, env, L.pow2(depth))>>>

def Activated(r: R.Rq, -ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32, +min: Nat, +start: Maybe<&2, List<&2, R.Inst>>,
    +snap: Cache.Snapshot, +hist: Cache.History, +env: Cache.Machine) -> Type:
  R.Rq{buf, tab, keys, n, +row, i, dc, +st, same} = r
  -q = Entry.status(R.qa.from(R.Rq{buf, tab, keys, n, row, i, dc, st, same}, ar, init, cap))
  Cold.Continue(U32.is_lt(row, cap), ar, q, st, init, min, Cache.Grew{hist, snap}, env) & Idle.Active(start, q)

def restored(r: R.Rq, +init: List<&2, Maybe<&2, U32>>, +cap: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +snap: Cache.Snapshot, +hist: Cache.History, +env: Cache.Machine, +a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +n: U32, +d: Nat,
    +old.best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +lim: Nat, +eq: {lim == L.pow2(31n) : Nat},
    +fit: N.lt(Frontier.count(Entry.machine(r)), lim), width: Idle.Width(start, Entry.machine(r)), buffers: Buffers(a, b, d, hist, env)) ->
    Activated(r, Cold.old.buffer(a, b, n, d, old.best), init, cap, L.pow2(d), start, snap, hist, env):
  R.Rq{_, _, _, _, +row, _, _, R.Vm{+xs, +best}, _} = r
  (hd, (os, (ss, reserve))) = buffers
  +flag = U32.is_lt(row, cap)
  +st = {R.Vm{xs, best} : R.Vm}
  +m = Same.count(xs)
  size : U32 = U32.from_nat(m)
  -ar = Cold.old.buffer(a, b, n, d, old.best)
  -q = R.qa.from.state(flag, st, ar, init)
  cast : {U32.to_nat(size) == m : Nat} = Reset.count.fit(m, lim, eq, fit)
  ready : Entry.From(flag, st, ar, q, init, L.pow2(d)) =
    Entry.reset(flag, xs, best, a, b, n, old.best, d, init, hd, os, ss, size, {==}, cast, lim, eq, fit)
  Idle.cached(flag, st, ar, q, init, start, snap, hist, env, L.pow2(d), width, reserve, ready)

def restored.ik(ik: R.Ik, buf: Array<U32>, t: Array<R.Tr>, +j: U32, +dc: R.Dc, +st: R.Vm,
    +init: List<&2, Maybe<&2, U32>>, +cap: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +snap: Cache.Snapshot, +hist: Cache.History, +env: Cache.Machine, +a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +n: U32, +d: Nat,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Frontier.count(st), lim), width: Idle.Width(start, st), buffers: Buffers(a, b, d, hist, env)) ->
    Activated(R.rq.ik(ik, buf, t, j, dc, st), Cold.old.buffer(a, b, n, d, best), init, cap, L.pow2(d), start, snap, hist, env):
  R.Ik{ix, count, id} = ik
  restored(R.Rq{buf, t, ix, count, id, j, dc, st, False{}}, init, cap, start, snap, hist, env, a, b, n, d, best, lim, eq, fit, width, buffers)

def After(rb: R.Rb, +snap: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +ix: R.Trie<List<&2, R.Ix>>,
    +env: Cache.Machine, -old: R.Ar, +min: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> Type:
  R.Rb{a, +j, +dc, +st} = rb
  Cache.Snapshot{+rows, +tab, +n} = snap
  +s = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +ik = R.intern(ix, n, cap, R.vm.key(st))
  -rq = R.rq.of(R.Rb{a, j, dc, st}, T.reify(R.Tr, tab), ix, n, cap)
  Intern.EntryAt(s, hist, d, cap, env, ik, rq, a, j, dc, st) & Activated(rq, old, init, cap, min, start, s, hist, env)

def after(rb: R.Rb, snap: Cache.Snapshot, +hist: Cache.History, +d: Nat, +cap: U32, +ix: R.Trie<List<&2, R.Ix>>,
    +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +n: U32, +cd: Nat, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    dep: N.lt(d, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(d)), ready: Round.Ready(snap, hist, d, cap, ix, env),
    buffers: Buffers(a, b, cd, hist, env), +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Frontier.count(Frontier.state(rb)), lim), width: Idle.Width(start, Frontier.state(rb))) ->
    After(rb, snap, hist, d, cap, ix, env, Cold.old.buffer(a, b, n, cd, best), L.pow2(cd), init, start):
  R.Rb{buf, +j, +dc, +st} = rb
  Cache.Snapshot{+rows, +tab, +count} = snap
  +s = {Cache.Snapshot{rows, tab, count} : Cache.Snapshot}
  +ik = R.intern(ix, count, cap, R.vm.key(st))
  t = T.reify(R.Tr, tab)
  (Intern.entry(rows, tab, count, hist, d, cap, env, ix, buf, j, dc, st, dep, capFit, ready),
    restored.ik(ik, buf, t, j, dc, st, init, cap, start, s, hist, env, a, b, n, cd, best, lim, eq, fit, width, buffers))

