import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Packed
import ./capture-activate-proof.bend as Activate
import ./capture-frontier-proof.bend as Frontier
import ./capture-loop-idle-proof.bend as Move
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-cold-resume-proof.bend as Snap
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-intern-proof.bend as Intern
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-terminal-proof.bend as Term
import ./capture-proof.bend as Cap
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def mapped(+fix: Loop.Fixed, st: R.Vm) -> R.Vm:
  Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)

def init(+fix: Loop.Fixed) -> List<&2, Maybe<&2, U32>>:
  Cap.offsets(Loop.whole(fix), Live.Init(fix))

def phase(flag: Bool, +fix: Loop.Fixed, +st: R.Vm, old: R.Ar) -> R.Qst:
  R.qa.from.state(flag, mapped(fix, st), old, init(fix))

def resumed(flag: Bool, +f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ik: R.Ik,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar, +room: Nat,
    on: {U32.is_lt(R.ik.id(ik), Live.CacheCap(fix)) == flag : Bool},
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    retained: Intern.Retained(snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ik, R.vm.key(mapped(fix, st))),
    continued: Cold.Continue(flag, old, phase(flag, fix, st, old), mapped(fix, st), init(fix), room, Cache.Grew{hist, snap}, Live.Engine(fix)),
    active: Idle.Active(Warm.start(fix), phase(flag, fix, st, old)),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, Term.qa(fix, Cache.Snapshot{Snap.rows(snap), Snap.table(snap), R.ik.n(ik)}, R.ik.keys(ik), R.ik.id(ik), i, dc,
      phase(flag, fix, st, old), False{})) == Loop.model(fix, s, p, st) : Input.Answer()}:
  match flag snap ik:
    case False{} Cache.Snapshot{rows, tab, _} R.Ik{keys, count, row}:
      Dispatch.plain(f, fix, Cache.Snapshot{rows, tab, count}, keys, row, s, p, i, dc, st, False{}, cursor, pike)
    case True{} Cache.Snapshot{+rows, +table, +n} R.Ik{+keys, +count, +row}:
      (+updated, (ready, named)) = retained
      +prior = {Cache.Snapshot{rows, table, n} : Cache.Snapshot}
      +next = {Cache.Snapshot{updated, table, count} : Cache.Snapshot}
      -ar = R.ar.reset(mapped(fix, st), old, init(fix))
      Dispatch.cached(f, fix, next, Cache.Grew{hist, prior}, keys, row, s, p, i, dc, st, ar, phase(True{}, fix, st, old), room, False{}, cursor,
        continued, active, ready, Dispatch.named(st, Loop.whole(fix), next, row, Live.CacheCap(fix), on, max, named), below)

def rq(+fix: Loop.Fixed, snap: Cache.Snapshot, ik: R.Ik, +i: U32, +dc: R.Dc, +st: R.Vm) -> R.Rq:
  R.rq.ik(ik, T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, Snap.table(snap)), i, dc, mapped(fix, st))

def from.ik(+fix: Loop.Fixed, snap: Cache.Snapshot, ik: R.Ik, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar) ->
    {R.qa.from(rq(fix, snap, ik, i, dc, st), old, init(fix), Live.CacheCap(fix)) ==
      Term.qa(fix, Cache.Snapshot{Snap.rows(snap), Snap.table(snap), R.ik.n(ik)}, R.ik.keys(ik), R.ik.id(ik), i, dc,
        phase(U32.is_lt(R.ik.id(ik), Live.CacheCap(fix)), fix, st, old), False{}) : R.Qa}:
  Cache.Snapshot{_, _, _} = snap
  R.Ik{_, _, _} = ik
  {==}

def restored(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, ik: R.Ik,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar, +room: Nat,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    retained: Intern.Retained(snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ik, R.vm.key(mapped(fix, st))),
    active: Activate.Activated(rq(fix, snap, ik, i, dc, st), old, init(fix), Live.CacheCap(fix), room, Warm.start(fix), snap, hist, Live.Engine(fix)),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, R.qa.from(rq(fix, snap, ik, i, dc, st), old, init(fix), Live.CacheCap(fix))) ==
      Loop.model(fix, s, p, st) : Input.Answer()}:
  Cache.Snapshot{+rows, +tab, +n} = snap
  R.Ik{+keys, +count, +row} = ik
  (buffers, live) = active
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +next = {Cache.Snapshot{rows, tab, count} : Cache.Snapshot}
  +k = {R.Ik{keys, count, row} : R.Ik}
  +flag = U32.is_lt(row, Live.CacheCap(fix))
  -qa = R.qa.from(rq(fix, before, k, i, dc, st), old, init(fix), Live.CacheCap(fix))
  -known = Term.qa(fix, next, keys, row, i, dc, phase(flag, fix, st, old), False{})
  Equal.trans(Input.Answer(), Loop.iterate(f, fix, qa), Loop.iterate(f, fix, known), Loop.model(fix, s, p, st),
    Equal.cong(R.Qa, Input.Answer(), q => Loop.iterate(f, fix, q), qa, known, from.ik(fix, before, k, i, dc, st, old)),
    resumed(flag, f, fix, before, hist, k, s, p, i, dc, st, old, room, {==}, max, cursor, retained, buffers, live, pike, below))

def after(+f: Nat, fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -old: R.Ar, +room: Nat,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix),
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, +ref: R.Vm,
    budget: N.le(1n+String.length(s), f), valid: S.scalars(s), at: Input.At(Loop.whole(fix), s, p, i),
    read: Input.Read(Loop.source(fix), i, dc), aligned: Input.Aligned(Loop.source(fix), s, p, i, dc),
    scan: {Pike.observed(st, Loop.runner(fix), String.get(s, 0n)) == Pike.observed(ref, Loop.runner(fix), String.get(s, 0n)) : R.Sc},
    act: Loop.after(fix, Loop.rb(fix, i, dc, st), snap, hist, ix, old, room)) ->
    {Loop.iterate(f, fix, Loop.resume(fix, Loop.rb(fix, i, dc, st), snap, ix, old)) == Loop.model(fix, s, p, ref) : Input.Answer()}:
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +seed, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  ((_, (_, (_, retained))), active) = act
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, seed, start, lead, asc, cap, depth} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +ik = R.intern(ix, n, cap, R.vm.key(mapped(k, st)))
  -qa = Loop.resume(k, Loop.rb(k, i, dc, st), before, ix, old)
  Dispatch.reference(f, k, qa, s, p, st, ref, scan,
    restored(f, k, before, hist, ik, s, p, i, dc, st, old, room, max, (budget, (valid, (at, (read, aligned)))), retained, active, pike, below))

def below(+f: Nat, fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, -old: R.Ar, +room: Nat,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    Loop.Below(f, fix, snap, hist, ix, old, room):
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +seed, +start, +lead, +asc, +cap, +depth} = fix
  after(f, Loop.Fixed{Input.Source{whole, len, limit}, env, seed, start, lead, asc, cap, depth}, snap, hist, ix, old, room, max, pike, goal)

def idle.fit(fix: Loop.Fixed, +j: U32, +c: U32, +lim: Nat,
    fit: N.lt(Cold.fuel(Live.Engine(fix)), lim)) -> N.lt(Frontier.count(Frontier.state(Loop.ready(fix, j, c))), lim):
  Loop.Fixed{Input.Source{+whole, +len, +limit}, Cache.Machine{+prog, +fuel, +slots, +any}, +seed, +start, +lead, +asc, +states, +depth} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, seed, start, lead, asc, states, depth} : Loop.Fixed}
  a = T.reify(U32, Packed.tree(whole))
  +bi = init(k)
  N.lt_of_le_of_lt(Frontier.count(Frontier.state(Loop.ready(k, j, c))), fuel, lim, Frontier.packed.idle(asc, a, len, j, c, prog, fuel, bi, start, any), fit)

def idle.width(fix: Loop.Fixed, +j: U32, +c: U32,
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix)))) ->
    Idle.Width(Warm.start(fix), Frontier.state(Loop.ready(fix, j, c))):
  Loop.Fixed{Input.Source{+whole, +len, +limit}, Cache.Machine{+prog, +fuel, +slots, +any}, +seed, +start, +lead, +asc, +states, +depth} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, seed, start, lead, asc, states, depth} : Loop.Fixed}
  Idle.idle.width(start, asc, T.reify(U32, Packed.tree(whole)), len, j, c, prog, fuel, init(k), any, first)

def idle.after(fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +j: U32, +c: U32, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +d: Nat, +lim: Nat,
    dep: N.lt(Live.Depth(fix), 32n), cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffers: Activate.Buffers(old, spare, d, hist, Live.Engine(fix)), eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Cold.fuel(Live.Engine(fix)), lim), first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix)))) ->
    Loop.after(fix, Loop.ready(fix, j, c), snap, hist, ix, Cold.old.buffer(old, spare, count, d, None{}), L.pow2(d)):
  Loop.Fixed{Input.Source{+whole, +len, +limit}, Cache.Machine{+prog, +fuel, +slots, +any}, +seed, +start, +lead, +asc, +states, +depth} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, seed, start, lead, asc, states, depth} : Loop.Fixed}
  Activate.after(Loop.ready(k, j, c), snap, hist, depth, states, ix, env, init(k), start, old, spare, count, d, None{},
    dep, cap, ready, buffers, lim, eq, idle.fit(k, j, c, lim, fit), idle.width(k, j, c, first))

def idle.step(+f: Nat, fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +tail: String, +p: U32, +i: U32, +c: U32, +w: U32, +row: U32, +same: Bool,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +d: Nat, +lim: Nat,
    dep: N.lt(Live.Depth(fix), 32n), cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffers: Activate.Buffers(old, spare, d, hist, Live.Engine(fix)), eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Cold.fuel(Live.Engine(fix)), lim), first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Cold.fuel(Live.Engine(fix))),
    next: Move.Next(Loop.source(fix), Loop.runner(fix), f, tail, (p + 1 : U32), c, Loop.ready(fix, (i + w : U32), c)),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Loop.idle(fix, snap, ix, row, i, c, w, Cold.old.buffer(old, spare, count, d, None{}), same)) ==
      Loop.model(fix, SCon{Chr{c}, tail}, p, R.Vm{Nil{}, None{}}) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +seed, +start, +lead, +asc, +states, +depth} = fix
  +k = {Loop.Fixed{src, Cache.Machine{prog, fuel, slots, any}, seed, start, lead, asc, states, depth} : Loop.Fixed}
  -ar = Cold.old.buffer(old, spare, count, d, None{})
  +room = L.pow2(d)
  Loop.step(f, k, snap, hist, ix, ar, room, tail, p, i, c, w, row, same, R.Vm{Nil{}, None{}}, {==},
    below(f, k, snap, hist, ix, ar, room, max, pike, goal),
    idle.after(k, snap, hist, ix, (i + w : U32), c, old, spare, count, d, lim, dep, cap, ready, buffers, eq, fit, first), next)
