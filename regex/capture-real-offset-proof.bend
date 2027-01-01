import Base
import ./regex.bend as R
import ./capture-cache-table-proof.bend as Cache
import ./capture-intern-proof.bend as Intern
import ./capture-proof.bend as Cap
import ./capture-cache-round-proof.bend as Round
import ./capture-entry-proof.bend as Entry
import ./capture-frontier-proof.bend as Frontier
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next(+whole: String, env: Cache.Machine, +st: R.Vm, +c: U32, +p: U32, +j: U32, +dc: R.Dc,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, at: {j == Cap.offset(whole, p) : U32}) ->
    {Intern.next(Cap.vm.state(Cap.Utf8Offsets{whole}, st), env, c, j, dc, Cap.offsets(whole, init), start) ==
      Cap.vm.state(Cap.Utf8Offsets{whole}, Intern.next(st, env, c, p, dc, init, start)) : R.Vm}:
  Cache.Machine{+prog, +fuel, _, +any} = env
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +peek = R.Dc.char(dc)
  +mapped = Cap.vm.state(pr, st)
  +bi = Cap.offsets(whole, init)
  +out = Cap.vm.state(pr, R.run.step(st, prog, fuel, init, start, any, p, Chr{c}, peek))
  %Equal.sym(U32, j, Cap.offset(whole, p), at) :
    {R.run.step(mapped, prog, fuel, bi, start, any, _, Chr{c}, peek) == out : R.Vm}
  Equal.sym(R.Vm, out, R.run.step(mapped, prog, fuel, bi, start, any, Cap.offset(whole, p), Chr{c}, peek),
    Cap.run.step(pr, st, prog, fuel, init, start, any, p, 0, Chr{c}, peek))

def advance(+whole: String, +env: Cache.Machine, +st: R.Vm, +c: U32, +p: U32, +j: U32, +dc: R.Dc,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, -ar: R.Ar, -a: Array<U32>, -tab: Array<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, at: {j == Cap.offset(whole, p) : U32}) ->
    {Intern.packed(env, Cap.vm.state(Cap.Utf8Offsets{whole}, st), ar, a, tab, ix, n, cap, j, dc, c, Cap.offsets(whole, init), start) ==
      R.qa.from(R.rq.real(U32.is_lt(n, cap), a, tab, ix, n, j, dc, Cap.vm.state(Cap.Utf8Offsets{whole}, Intern.next(st, env, c, p, dc, init, start)), cap),
        ar, Cap.offsets(whole, init), cap) : R.Qa}:
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +mapped = Cap.vm.state(pr, st)
  +bi = Cap.offsets(whole, init)
  +out = Cap.vm.state(pr, Intern.next(st, env, c, p, dc, init, start))
  -got = Intern.packed(env, mapped, ar, a, tab, ix, n, cap, j, dc, c, bi, start)
  +room = U32.is_lt(n, cap)
  +nextByte = Intern.next(mapped, env, c, j, dc, bi, start)
  -mid = R.qa.from(R.rq.real(room, a, tab, ix, n, j, dc, nextByte, cap), ar, bi, cap)
  -want = R.qa.from(R.rq.real(room, a, tab, ix, n, j, dc, out, cap), ar, bi, cap)
  Equal.trans(R.Qa, got, mid, want, Intern.real.vm(mapped, ar, a, tab, ix, n, cap, j, dc, c, env, bi, start),
    Equal.cong(R.Vm, R.Qa, vm => R.qa.from(R.rq.real(room, a, tab, ix, n, j, dc, vm, cap), ar, bi, cap), nextByte, out,
      next(whole, env, st, c, p, j, dc, init, start, at)))

def machine.ik(ik: R.Ik, -a: Array<U32>, -tab: Array<R.Tr>, +j: U32, +dc: R.Dc, +st: R.Vm) ->
    {Entry.machine(R.rq.ik(ik, a, tab, j, dc, st)) == st : R.Vm}:
  R.Ik{_, _, _} = ik
  {==}

def machine(use: Bool, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +j: U32, +dc: R.Dc, +st: R.Vm, +cap: U32) ->
    {Entry.machine(R.rq.real(use, a, tab, ix, n, j, dc, st, cap)) == st : R.Vm}:
  match use:
    case False{}:
      {==}
    case True{}:
      machine.ik(R.intern(ix, n, cap, R.vm.key(st)), a, tab, j, dc, st)

def After(+use: Bool, +snap: Cache.Snapshot, +hist: Cache.History, +depth: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, -a: Array<U32>, +j: U32, +dc: R.Dc, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat) -> Type:
  Cache.Snapshot{+rows, +tab, +n} = snap
  -r = R.rq.real(use, a, T.reify(R.Tr, tab), ix, n, j, dc, st, cap)
  -ar = {R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best} : R.Ar}
  Intern.Real(use, Cache.Snapshot{rows, tab, n}, hist, depth, cap, env, ix, r, a, j, dc, st) &
    Entry.From(U32.is_lt(Entry.row(r), cap), st, ar, Entry.status(R.qa.from(r, ar, init, cap)), init, L.pow2(d))

def attach(-r: R.Rq, +st: R.Vm, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +d: Nat, +cap: U32, same: {Entry.machine(r) == st : R.Vm},
    cert: Entry.From(U32.is_lt(Entry.row(r), cap), Entry.machine(r), R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best},
      Entry.status(R.qa.from(r, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best}, init, cap)), init, L.pow2(d))) ->
    Entry.From(U32.is_lt(Entry.row(r), cap), st, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best},
      Entry.status(R.qa.from(r, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best}, init, cap)), init, L.pow2(d)):
  -ar = {R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), used, U32.shln(1, d), best} : R.Ar}
  %same : Entry.From(U32.is_lt(Entry.row(r), cap), _, ar, Entry.status(R.qa.from(r, ar, init, cap)), init, L.pow2(d))
  cert

def certified(+use: Bool, +snap: Cache.Snapshot, +hist: Cache.History, +depth: Nat, +cap: U32, +env: Cache.Machine,
    +ix: R.Trie<List<&2, R.Ix>>, +input: T.Tree<U32>, +j: U32, +dc: R.Dc, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat,
    dep: N.lt(depth, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(depth)),
    before: Round.Ready(snap, hist, depth, cap, ix, env),
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fit: N.lt(Frontier.count(st), lim)) ->
    After(use, snap, hist, depth, cap, env, ix, T.reify(U32, input), j, dc, st, init, old, spare, used, best, d):
  Cache.Snapshot{+rows, +tab, +n} = snap
  -a = T.reify(U32, input)
  -t = T.reify(R.Tr, tab)
  -r = R.rq.real(use, a, t, ix, n, j, dc, st, cap)
  +same = machine(use, a, t, ix, n, j, dc, st, cap)
  sized : N.lt(Frontier.count(Entry.machine(r)), lim) =
    (%Equal.sym(R.Vm, Entry.machine(r), st, same) : N.lt(Frontier.count(_), lim); fit)
  (Intern.real(use, rows, tab, n, hist, depth, cap, env, ix, a, j, dc, st, dep, capFit, before),
    attach(r, st, old, spare, used, best, init, d, cap, same,
      Entry.from(R.rq.real(use, T.reify(U32, input), T.reify(R.Tr, tab), ix, n, j, dc, st, cap), old, spare, used, best, d, init, cap, hd, os, ss, lim, eq, sized)))