import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./byte-pike-restart-proof.bend as Restart
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-start-proof.bend as Start
import ./capture-loop-terminal-proof.bend as Term
import ./capture-cold-round-proof.bend as Cold
import ./capture-exit-proof.bend as Exit
import ./capture-entry-proof.bend as Entry
import ./capture-proof.bend as Cap
import ./capture-frontier-proof.bend as Frontier
import ./capture-idle-cache-proof.bend as Idle
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def buffer(fix: Loop.Fixed) -> Array<U32>:
  T.reify(U32, Packed.tree(Loop.whole(fix)))

def input(+fix: Loop.Fixed, +i: U32, +dc: R.Dc, st: R.Vm) -> R.Rb:
  R.Rb{buffer(fix), i, dc, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)}

def init(+fix: Loop.Fixed) -> List<&2, Maybe<&2, U32>>:
  Cap.offsets(Loop.whole(fix), Live.Init(fix))

def machine(+fix: Loop.Fixed, +tab: Nat, +i: U32, +dc: R.Dc, st: R.Vm) -> R.Rq:
  Start.state(input(fix, i, dc, st), tab, Live.CacheCap(fix))

def seeded(+fix: Loop.Fixed, +tab: Nat, +i: U32, +dc: R.Dc, st: R.Vm) -> R.Qa:
  R.qa.seed(machine(fix, tab, i, dc, st), init(fix))

def seed.frame(+fix: Loop.Fixed, +i: U32, +dc: R.Dc, +st: R.Vm, ik: R.Ik, -tab: Array<R.Tr>) ->
    {R.qa.seed(R.rq.ik(ik, buffer(fix), tab, i, dc, st), init(fix)) ==
      R.Qa{buffer(fix), tab, R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), i, dc, R.qa.status(R.ar.new(st, init(fix))), False{}} : R.Qa}:
  R.Ik{_, _, _} = ik
  {==}

def solve(+f: Nat, fix: Loop.Fixed, +tableDepth: Nat, +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm,
    tableShape: {tableDepth == Nat.add(Live.Depth(fix), 7n) : Nat}, cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    ready: Start.Initial(input(fix, i, dc, st), Live.Depth(fix), tableDepth, Live.CacheCap(fix), Live.Engine(fix), init(fix), Warm.start(fix)),
    goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, seeded(fix, tableDepth, i, dc, st)) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{+src, +env, +caps, +start, +lead, +asc, +cap, +d} = fix
  ((_, (_, (_, (+rows, (cache, named))))), (buffers, active)) = ready
  +k = {Loop.Fixed{src, env, caps, start, lead, asc, cap, d} : Loop.Fixed}
  +mapped = Cap.vm.state(Cap.Utf8Offsets{Loop.whole(k)}, st)
  +ik = R.intern(R.TTip{}, 0, cap, R.vm.key(mapped))
  +hist = {Cache.Grew{Cache.Cold{}, Start.empty(d)} : Cache.History}
  +table = A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{})
  +snap = {Cache.Snapshot{rows, table, R.ik.n(ik)} : Cache.Snapshot}
  -ar = R.ar.new(mapped, init(k))
  -q = Entry.status(seeded(k, tableDepth, i, dc, st))
  -t = Array.new(R.Tr, tableDepth, R.TrNo{})
  +exact : {T.reify(R.Tr, table) == t : Array<R.Tr>} =
    (%Equal.sym(Nat, tableDepth, Nat.add(d, 7n), tableShape) : {T.reify(R.Tr, table) == Array.new(R.Tr, _, R.TrNo{}) : Array<R.Tr>};
      A.fill.bridge(R.Tr, Nat.add(d, 7n), R.TrNo{}))
  +frame : {seeded(k, tableDepth, i, dc, st) == Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, R.qa.status(ar), False{}) : R.Qa} =
    (%Equal.sym(Array<R.Tr>, T.reify(R.Tr, table), t, exact) :
      {seeded(k, tableDepth, i, dc, st) == R.Qa{buffer(k), _, R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), i, dc, R.qa.status(ar), False{}} : R.Qa};
      seed.frame(k, i, dc, mapped, ik, t))
  stable : {q == R.qa.status(ar) : R.Qst} = Start.status(ik, buffer(k), t, i, dc, mapped, init(k))
  same : {seeded(k, tableDepth, i, dc, st) == Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, q, False{}) : R.Qa} =
    Equal.trans(R.Qa, seeded(k, tableDepth, i, dc, st), Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, R.qa.status(ar), False{}),
      Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, q, False{}), frame,
      Equal.cong(R.Qst, R.Qa, status => Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, status, False{}),
        R.qa.status(ar), q, Equal.sym(R.Qst, q, R.qa.status(ar), stable)))
  %Equal.sym(R.Qa, seeded(k, tableDepth, i, dc, st), Term.qa(k, snap, R.ik.keys(ik), R.ik.id(ik), i, dc, q, False{}), same) :
    {Loop.iterate(f, k, _) == Loop.model(k, s, p, st) : Input.Answer()}
  goal(snap, hist, R.ik.keys(ik), R.ik.id(ik), s, p, i, dc, st, ar, q, L.pow2(2n), False{}, cursor,
    (cache, (buffers, (active, Dispatch.named(st, Loop.whole(k), snap, R.ik.id(ik), named)))))


def start.fixed(src: Input.Source, env: Cache.Machine, +caps: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> Loop.Fixed:
  Input.Source{+whole, +len, +limit} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +small = U32.is_lt(len, 4096)
  +wide = Nat.is_ge(fuel, 300n)
  Loop.Fixed{Input.Source{whole, len, limit}, Cache.Machine{prog, fuel, slots, any}, caps, start, lead, asc,
    Start.capacity(small, wide), Start.depth(small, wide)}

def table.shape(+d: Nat, +td: Nat, +cap: U32, layout: Start.Layout(d, td, cap)) -> {td == Nat.add(d, 7n) : Nat}:
  (eq, _) = layout
  eq

def started(+src: Input.Source, +env: Cache.Machine, +caps: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>, +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm,
    +lim: Nat, limit: {lim == L.pow2(31n) : Nat}, sized: N.lt(Cold.fuel(env), lim),
    first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env)),
    +seed: {R.rb.seed(R.dec(buffer(start.fixed(src, env, caps, start, lead, asc)), Input.source.len(src), i), i,
      Cold.program(env), Cold.fuel(env), Cap.offsets(Input.source.whole(src), caps), start) ==
      input(start.fixed(src, env, caps, start, lead, asc), i, dc, st) : R.Rb},
    cursor: Induct.Cursor(Restart.rounds(Input.source.len(src), i), src, s, p, i, dc),
    goal: Induct.Goal(Restart.rounds(Input.source.len(src), i), start.fixed(src, env, caps, start, lead, asc))) ->
    {Start.start(Input.source.len(src), i, buffer(start.fixed(src, env, caps, start, lead, asc)), env,
      Cap.offsets(Input.source.whole(src), caps), start, asc) ==
      Loop.model(start.fixed(src, env, caps, start, lead, asc), s, p, st) : Input.Answer()}:
  Input.Source{+whole, +len, +max} = src
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +x = {Input.Source{whole, len, max} : Input.Source}
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = start.fixed(x, e, caps, start, lead, asc)
  +small = U32.is_lt(len, 4096)
  +wide = Nat.is_ge(fuel, 300n)
  +td = Start.table.depth(small, wide)
  +f = Restart.rounds(len, i)
  -physical = R.rb.seed(R.dec(buffer(k), len, i), i, prog, fuel, init(k), start)
  check : Start.Initial(physical, Live.Depth(k), td, Live.CacheCap(k), e, init(k), start) =
    Start.initialized(R.dec(buffer(k), len, i), e, len, i, init(k), start, lim, limit, sized, first)
  checkedInput : Start.Initial(input(k, i, dc, st), Live.Depth(k), td, Live.CacheCap(k), e, init(k), start) =
    (%seed : Start.Initial(_, Live.Depth(k), td, Live.CacheCap(k), e, init(k), start); check)
  table = table.shape(Live.Depth(k), td, Live.CacheCap(k), Start.layout(small, wide))
  -runtime = Start.start(len, i, buffer(k), e, init(k), start, asc)
  -ready = input(k, i, dc, st)
  -next = Loop.iterate(f, k, seeded(k, td, i, dc, st))
  -want = Loop.model(k, s, p, st)
  same : {runtime == next : Input.Answer()} =
    Equal.trans(Input.Answer(), runtime, Start.start.run(len, i, buffer(k), e, init(k), start, asc), next,
      Equal.sym(Input.Answer(), Start.start.run(len, i, buffer(k), e, init(k), start, asc), runtime,
        Start.drive(len, i, buffer(k), e, init(k), start, asc)),
      Equal.cong(R.Rb, Input.Answer(), r => Exit.run(f, R.qa.seed(Start.state(r, td, Live.CacheCap(k)), init(k)),
        len, e, init(k), start, asc, Live.CacheCap(k)), physical, ready, seed))
  Equal.trans(Input.Answer(), runtime, next, want, same, solve(f, k, td, s, p, i, dc, st, table, cursor, checkedInput, goal))
