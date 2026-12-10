import Base
import ./regex.bend as R
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-learn-proof.bend as Learn
import ./capture-proof.bend as Cap
import ./capture-replay-offset-proof.bend as Offset
import ./capture-cold-buffer-proof.bend as Buffer
import ./capture-cold-state-proof.bend as State
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-fresh-proof.bend as Fresh
import ./capture-live-cold-proof.bend as Frame
import ./capture-origin-proof.bend as Origin
import ./dfa-column-proof.bend as Col
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def move(-cached: Bool, -byte: R.Vm, -mapped: R.Vm, -old: R.Ar, -q: R.Qst, +init: List<&2, Maybe<&2, U32>>,
    +min: Nat, -hist: Cache.History, +env: Cache.Machine, eq: {byte == mapped : R.Vm},
    before: Cold.Continue(cached, old, q, byte, init, min, hist, env)) ->
    Cold.Continue(cached, old, q, mapped, init, min, hist, env):
  %eq : Cold.Continue(cached, old, q, _, init, min, hist, env)
  before

# The continuation retains the real byte replay buffer and its reservations.
# Only the description of its logical VM changes to mapped scalar captures.
def replay(-cached: Bool, env: Cache.Machine, +whole: String, +st: R.Vm, +c: U32, +p: U32, +j: U32, +dc: R.Dc,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, -r: R.Rq, -old: R.Ar, -q: R.Qst,
    +min: Nat, -hist: Cache.History, pos: {j == Cap.offset(whole, p) : U32},
    exact: {Entry.machine(r) == Learn.replay.lr(Round.real.learn(env, Cap.vm.state(Cap.Utf8Offsets{whole}, st), c),
      Cap.vm.state(Cap.Utf8Offsets{whole}, st), Cap.offsets(whole, init), j, start, R.Dc.char(dc)) : R.Vm},
    before: Cold.Continue(cached, old, q, Entry.machine(r), Cap.offsets(whole, init), min, hist, env)) ->
    Cold.Continue(cached, old, q, Cap.vm.state(Cap.Utf8Offsets{whole}, Learn.replay.lr(Round.real.learn(env, st, c),
      st, init, p, start, R.Dc.char(dc))), Cap.offsets(whole, init), min, hist, env):
  Cache.Machine{+prog, +fuel, +n, +all} = env
  +machine = {Cache.Machine{prog, fuel, n, all} : Cache.Machine}
  +projection = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +byte = Cap.vm.state(projection, st)
  +bi = Cap.offsets(whole, init)
  +peek = R.Dc.char(dc)
  +out = Learn.replay.lr(R.learn(byte, c, prog, fuel, n, all), byte, bi, j, start, peek)
  +mapped = Cap.vm.state(projection, Learn.replay.lr(R.learn(st, c, prog, fuel, n, all), st, init, p, start, peek))
  move(cached, Entry.machine(r), mapped, old, q, bi, min, hist, machine,
    Equal.trans(R.Vm, Entry.machine(r), out, mapped, exact, Offset.round(whole, st, n, prog, fuel, c, all, init, p, j, start, peek, pos)), before)

def runtime(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +depth: Nat, +cap: U32,
    env: Cache.Machine, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, -a: Array<U32>, +j: U32, +dc: R.Dc,
    +whole: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +p: U32, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +d: Nat,
    +priorBest: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Type:
  +st = {R.Vm{xs, best} : R.Vm}
  +byte = Cap.vm.state(Cap.Utf8Offsets{whole}, st)
  +bi = Cap.offsets(whole, init)
  +idx = Col.offset(row, c)
  -ar = Cold.old.buffer(old, spare, count, d, priorBest)
  -r = Cold.learner(env, byte, a, T.reify(R.Tr, tab), ix, n, cap, idx, j, dc, c, bi, start)
  -got = R.qa.from(r, ar, bi, cap)
  +want = Cap.vm.state(Cap.Utf8Offsets{whole}, Learn.replay.lr(Round.real.learn(env, st, c), st, init, p, start, R.Dc.char(dc)))
  Frame.Assembled(rows, tab, n, hist, depth, cap, env, row, c, r, a, j, dc, ar, bi) &
    Cold.Continue(U32.is_lt(Entry.row(r), cap), ar, Entry.status(got), want, bi, L.pow2(d),
      Cache.Wrote{hist, Cache.Snapshot{rows, tab, n}, row, c, Entry.row(r)}, env)

def round(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History, +depth: Nat, +cap: U32,
    env: Cache.Machine, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, +input: T.Tree<U32>, +j: U32, +dc: R.Dc,
    +whole: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +p: U32, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +d: Nat,
    +priorBest: Maybe<&2, List<&2, Maybe<&2, U32>>>, +lim: Nat,
    dep: N.lt(depth, 32n), capFit: N.le(U32.to_nat(cap), L.pow2(depth)),
    +rowEq: {(Col.offset(row, c) / 128 : U32) == row : U32}, ascii: N.lt(U32.to_nat(c), 128n),
    live: N.lt(U32.to_nat(row), U32.to_nat(n)), +named: {R.vm.key(Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best})) == T.read(R.Sk, rows, row) : R.Sk},
    before: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, depth, cap, ix, env),
    prior: Buffer.Prior(Fresh.flag(Round.real.learn(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), c)), start, R.Dc.char(dc),
      Origin.ops(Round.real.learn(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), c)), L.pow2(d)),
    reserves: Capacity.Reserves(hist, env, L.pow2(d)), hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(Cold.fuel(env), lim), pos: {j == Cap.offset(whole, p) : U32}) ->
    runtime(rows, tab, n, hist, depth, cap, env, ix, row, c, T.reify(U32, input), j, dc, whole, xs, best, init, start, p, old, spare, count, d, priorBest):
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +projection = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +ms = Cap.threads(projection, xs)
  +mb = Cap.best(projection, best)
  +byte = {R.Vm{ms, mb} : R.Vm}
  +bi = Cap.offsets(whole, init)
  +idx = Col.offset(row, c)
  +lr = R.learn(byte, c, prog, fuel, slots, any)
  +snap = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  -a = T.reify(U32, input)
  -t = T.reify(R.Tr, tab)
  -r = Cold.learner(e, byte, a, t, ix, n, cap, idx, j, dc, c, bi, start)
  -ar = Cold.old.buffer(old, spare, count, d, priorBest)
  -got = R.qa.from(r, ar, bi, cap)
  -keep = U32.is_lt(Entry.row(r), cap)
  -nextHist = {Cache.Wrote{hist, snap, (idx / 128 : U32), c, Entry.row(r)} : Cache.History}
  +atRow : {R.vm.key(byte) == Cold.source(snap, (idx / 128 : U32)) : R.Sk} =
    (%Equal.sym(U32, (idx / 128 : U32), row, rowEq) : {R.vm.key(byte) == Cold.source(snap, _) : R.Sk}; named)
  continued : Cold.Continue(keep, ar, Entry.status(got), Entry.machine(r), bi, L.pow2(d), nextHist, e) =
    Cold.learned(e, byte, snap, hist, T.reify(U32, input), T.reify(R.Tr, tab), ix, n, cap, idx, j, dc, c, bi, start, old, spare, count, d, priorBest,
      atRow, prior, reserves, hd, os, ss, lim, eq, fuelFit)
  +mapped = Cap.vm.state(projection, Learn.replay.lr(Round.real.learn(e, R.Vm{xs, best}, c), R.Vm{xs, best}, init, p, start, R.Dc.char(dc)))
  (Frame.attach(rows, tab, n, hist, depth, cap, e, row, c,
    Cold.learner(e, byte, T.reify(U32, input), T.reify(R.Tr, tab), ix, n, cap, idx, j, dc, c, bi, start), a, j, dc, ar, bi,
    State.physical(rows, tab, n, hist, depth, cap, e, ix, row, c, a, j, dc, ms, mb, bi, start, dep, capFit, rowEq, ascii, live, named, before)),
    (%rowEq : Cold.Continue(keep, ar, Entry.status(got), mapped, bi, L.pow2(d), Cache.Wrote{hist, snap, _, c, Entry.row(r)}, e);
      replay(keep, e, whole, R.Vm{xs, best}, c, p, j, dc, init, start, r, ar, Entry.status(got), L.pow2(d), nextHist, pos,
        Cold.learn.vm(lr, a, t, ix, n, cap, idx, (idx / 128 : U32), j, dc, byte, bi, start), continued)))
