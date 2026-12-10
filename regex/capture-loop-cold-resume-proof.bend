import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-array-proof.bend as Ar
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cold-offset-proof.bend as Offset
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./capture-replay-offset-proof.bend as Replay
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ./dfa-first-proof.bend as First
import ./pike-skip-proof.bend as Pike
import ../encoding/utf8-arithmetic-proof.bend as Word
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-resume-proof.bend as Cold
import ./capture-cold-round-proof.bend as Buffer
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-cold-flag-proof.bend as Flag
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-spin-resume-proof.bend as Spun
import ./capture-loop-state-proof.bend as State
import ./capture-loop-terminal-proof.bend as Term
import ./capture-loop-warm-key-proof.bend as Key
import ./capture-same-proof.bend as Same
import ./capture-spin-ready-proof.bend as Spin
import ./capture-spin-refine-proof.bend as Refine
import ./capture-round-frame-proof.bend as Frame
import ./byte-pike-idle-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def row.key(+rows: T.Tree<R.Sk>, +n: U32, +dst: U32, +key: R.Sk,
    cert: N.lt(U32.to_nat(dst), U32.to_nat(n)) & {key == T.read(R.Sk, rows, dst) : R.Sk}) ->
    {key == T.read(R.Sk, rows, dst) : R.Sk}:
  (_, named) = cert
  named

def sound(+snap: Cache.Snapshot, +hist: Cache.History, +depth: Nat, +cap: U32, +ix: R.Trie<List<&2, R.Ix>>, +env: Cache.Machine,
    ready: Round.Ready(snap, hist, depth, cap, ix, env)) -> Cache.Sound(hist, snap, depth, env):
  Cache.Snapshot{_, _, _} = snap
  (_, (_, (_, (_, proof)))) = ready
  proof

def state(-A: Type, -B: Type, -C: Type, kept: A & B, named: C) -> A & B & C:
  (loaded, active) = kept
  (loaded, (active, named))

# The new cell is already visible to spin; use the updated table's soundness.
def spin(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +dst: U32,
    +s: String, +p: U32, +j: U32, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +out: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +last: U32,
    +lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    +same: {out == R.Vm{h <> xs, best} : R.Vm},
    +ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffers: Buffer.ready(ar, q, Resume.mapped(fix, out), room, hist, Live.Engine(fix)) & Idle.Active(Warm.start(fix), q),
    +named: Induct.Named(out, snap, dst),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, dc), head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), bounds: Input.Bound(Loop.source(fix)),
    dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    inside: {U32.is_lt(dst, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    goal: Induct.Goal(f, fix)) ->
    {Live.spin(f, fix, Term.qa(fix, snap, ix, dst, j, dc, q, True{})) == Loop.model(fix, s, p, out) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (budget, (valid, (at, (read, aligned)))) = cursor
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +snapshot = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +prior = {R.Vm{h <> xs, best} : R.Vm}
  -got = R.qa.spin.if(True{}, T.reify(U32, Packed.tree(Loop.whole(k))), T.reify(R.Tr, tab), ix, n, dst, j, dc, q, f, Input.source.len(src), cap)
  cell : Induct.NamedAt(prior, rows, n, dst) = (%same : Induct.NamedAt(_, rows, n, dst); named)
  exact = row.key(rows, n, dst, R.vm.key(prior), Term.row.cert(rows, n, dst, cap, R.vm.key(prior), inside,
    (%lastEq : N.le(U32.to_nat(cap), U32.to_nat(_)); max), cell))
  Spun.after(f, k, snapshot, hist, ix, dst, s, p, j, out, ar, q, room, got,
    (ready, state(Buffer.ready(ar, q, Resume.mapped(k, out), room, hist, env), Idle.Active(start, q), Induct.Named(out, snapshot, dst), buffers, named)),
    goal, budget, valid,
    (%Equal.sym(R.Vm, out, prior, same) : Spin.After(f, src, s, p, j, tab, ix, n, dst, cap, q, got, env, init, _);
      Spin.run(True{}, f, src, s, p, j, rows, tab, ix, n, dst, cap, dc, q, env, init, h <> xs, best, hist, depth, last,
        lastEq, fit, exact, code, tags, dep, capFit, sound(snapshot, hist, depth, cap, ix, env, ready), bounds, at, read, head, aligned)))

def cached(same: Bool, +f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +dst: U32,
    +s: String, +p: U32, +j: U32, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +out: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +last: U32,
    lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    identity: Flag.If(same, dst, row, out, R.Vm{h <> xs, best}),
    +ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffers: Buffer.ready(ar, q, Resume.mapped(fix, out), room, hist, Live.Engine(fix)) & Idle.Active(Warm.start(fix), q),
    named: Induct.Named(out, snap, dst),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, dc), head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), bounds: Input.Bound(Loop.source(fix)),
    dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    inside: {U32.is_lt(dst, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    goal: Induct.Goal(f, fix)) ->
    {Live.spin(f, fix, Term.qa(fix, snap, ix, dst, j, dc, q, same)) == Loop.model(fix, s, p, out) : Input.Answer()}:
  match same fix:
    case False{} Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth}:
      +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
      goal(snap, hist, ix, dst, s, p, j, dc, out, ar, q, room, False{}, cursor,
        (ready, state(Buffer.ready(ar, q, Resume.mapped(k, out), room, hist, env), Idle.Active(start, q), Induct.Named(out, snap, dst), buffers, named)))
    case True{} k:
      (_, vm) = identity
      spin(f, k, snap, hist, ix, dst, s, p, j, dc, h, xs, best, out, ar, q, room, last, lastEq, fit, vm, ready, buffers, named, cursor, head,
        code, tags, bounds, dep, capFit, inside, max, goal)

def fallback(same: Bool, +f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +dst: U32,
    +s: String, +p: U32, +j: U32, +dc: R.Dc, +prior: R.Vm, +out: R.Vm, -q: R.Qst,
    identity: Flag.If(same, dst, row, out, prior), inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool},
    outside: {U32.is_lt(dst, Live.CacheCap(fix)) == False{} : Bool}, plain: {q == R.QPlain{Resume.mapped(fix, out)} : R.Qst},
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, dc), pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix))) ->
    {Live.spin(f, fix, Term.qa(fix, snap, ix, dst, j, dc, q, same)) == Loop.model(fix, s, p, out) : Input.Answer()}:
  match same fix:
    case False{} Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth}:
      +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
      %Equal.sym(R.Qst, q, R.QPlain{Resume.mapped(k, out)}, plain) :
        {Loop.iterate(f, k, Term.qa(k, snap, ix, dst, j, dc, _, False{})) == Loop.model(k, s, p, out) : Input.Answer()}
      Dispatch.plain(f, k, snap, ix, dst, s, p, j, dc, out, False{}, cursor, pike)
    case True{} k:
      (dstEq, _) = identity
      Empty.absurd({Live.spin(f, k, Term.qa(k, snap, ix, dst, j, dc, q, True{})) == Loop.model(k, s, p, out) : Input.Answer()},
        B.true_ne_false()(Equal.trans(Bool, True{}, U32.is_lt(row, Live.CacheCap(k)), False{},
          Equal.sym(Bool, U32.is_lt(row, Live.CacheCap(k)), True{}, inside),
          (%dstEq : {U32.is_lt(_, Live.CacheCap(k)) == False{} : Bool}; outside))))

def activated(vm: R.Vm, -ar: R.Ar, -q: R.Qst, +start: Maybe<&2, List<&2, R.Inst>>, +hist: Cache.History, +env: Cache.Machine, +room: Nat,
    first: State.FirstRoom(start, room), kept: Buffer.ready(ar, q, vm, room, hist, env)) ->
    Buffer.ready(ar, q, vm, room, hist, env) & Idle.Active(start, q):
  R.Vm{+xs, +best} = vm
  ((+status, (+d, (+a, (+b, (+n, (+same, (+dep, (+size, (+count, (+os, (+ss, lower))))))))))), reserve) = kept
  +st = {R.Vm{xs, best} : R.Vm}
  +width : N.le(room, L.pow2(d)) = lower
  (((status, (d, (a, (b, (n, (same, (dep, (size, (count, (os, (ss, width))))))))))), reserve),
    State.active(start, st, ar, q, room, first, (status, (d, (a, (b, (n, (same, (dep, (size, (count, (os, (ss, width)))))))))))))

def resume(keep: Bool, +same: Bool, +f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History,
    +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +dst: U32, +j: U32, +dc: R.Dc, +p: U32, +s: String,
    +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +out: R.Vm, -old: R.Ar, -q: R.Qst,
    +room: Nat, +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    identity: Flag.If(same, dst, row, out, R.Vm{h <> xs, best}), source: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool},
    actual: {U32.is_lt(dst, Live.CacheCap(fix)) == keep : Bool},
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    saved: Buffer.Continue(keep, old, q, Resume.mapped(fix, out), Resume.init(fix), room, hist, Live.Engine(fix)),
    named: Induct.Named(out, snap, dst), first: State.FirstRoom(Warm.start(fix), room),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, dc), head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), bounds: Input.Bound(Loop.source(fix)),
    dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Live.spin(f, fix, Term.qa(fix, snap, ix, dst, j, dc, q, same)) == Loop.model(fix, s, p, out) : Input.Answer()}:
  match keep:
    case False{}:
      fallback(same, f, fix, snap, ix, row, dst, s, p, j, dc, R.Vm{h <> xs, best}, out, q, identity, source, actual, saved, cursor, pike)
    case True{}:
      -ar = R.ar.reset(Resume.mapped(fix, out), old, Resume.init(fix))
      bundle = activated(Resume.mapped(fix, out), ar, q, Warm.start(fix), hist, Live.Engine(fix), room, first, saved)
      cached(same, f, fix, snap, hist, ix, row, dst, s, p, j, dc, h, xs, best, out, ar, q, room, last, lastEq, fit,
        identity, ready, bundle, named,
        cursor, head, code, tags, bounds, dep, capFit, actual, max, goal)

def rebuild(+fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, ik: R.Ik, +i: U32, +dc: R.Dc, -q: R.Qst, +same: Bool) ->
    {Frame.rebuild((T.reify(U32, Packed.tree(Loop.whole(fix))), (ik, (i, dc))), T.reify(R.Tr, tab), q, same) ==
      Term.qa(fix, Cache.Snapshot{rows, tab, R.ik.n(ik)}, R.ik.keys(ik), R.ik.id(ik), i, dc, q, same) : R.Qa}:
  R.Ik{_, _, _} = ik
  {==}

def below(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +row: U32, +c: U32, +j: U32, +d: U32, +dw: U32,
    +p: U32, +s: String, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -old: R.Ar, +room: Nat,
    +last: U32, lastEq: {last == R.seed.id() : U32}, +fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    first: State.FirstRoom(Warm.start(fix), room),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, R.Dc{d, dw}), head: {R.Dc.char(R.Dc{d, dw}) == String.get(s, 0n) : Maybe<&2, Char>},
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), bounds: Input.Bound(Loop.source(fix)),
    dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, Cold.rows(snap), row) : R.Sk},
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    Cold.Below(f, fix, snap, hist, row, c, j, R.Dc{d, dw}, p, s,
      Warm.next(Live.Engine(fix), R.Vm{h <> xs, best}, c, p, Live.Init(fix), Warm.start(fix), R.Dc{d, dw}), R.Vm{h <> xs, best},
      T.reify(U32, Packed.tree(Loop.whole(fix))), old, room):
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +prior = {R.Vm{h <> xs, best} : R.Vm}
  +dc = {R.Dc{d, dw} : R.Dc}
  +out = Warm.next(env, prior, c, p, init, start, dc)
  +ik => +b => q => +same => identity => ready => target => saved =>
    +dst = R.ik.id(ik)
    +count = R.ik.n(ik)
    +table = Cache.replaced(tab, rows, env, row, c, dst)
    +next = {Cache.Snapshot{b, table, count} : Cache.Snapshot}
    -from = Frame.rebuild((T.reify(U32, Packed.tree(Loop.whole(k))), (ik, (j, dc))), T.reify(R.Tr, table), q, same)
    -to = Term.qa(k, next, R.ik.keys(ik), dst, j, dc, q, same)
    %Equal.sym(R.Qa, from, to, rebuild(k, b, table, ik, j, dc, q, same)) :
      {Live.spin(f, k, _) == Loop.model(k, s, p, out) : Input.Answer()};
    resume(U32.is_lt(dst, cap), same, f, k, next, Cache.Wrote{hist, before, row, c, dst}, R.ik.keys(ik), row, dst, j, dc, p, s, h, xs,
      best, out, old, q, room, last, lastEq, fit, identity, inside, {==}, ready, saved,
      Key.replay(b, count, T.read(R.Sk, rows, row), dst, prog, fuel, slots, any, prior, c, d, p, init, start, last, out, fit, {==}, named, target),
      first, cursor, head, code, tags, bounds, dep, capFit, max, pike, goal)

def first.room(start: Maybe<&2, List<&2, R.Inst>>, +env: Cache.Machine, +room: Nat,
    first: Idle.FirstSet(start, Buffer.program(env), Buffer.fuel(env)), width: State.FirstRoom(start, room)) ->
    Buffer.FirstRoom(start, env, room):
  match start env:
    case None{} Cache.Machine{_, _, _, _}:
      Unit{}
    case Some{_} Cache.Machine{_, _, _, _}:
      (first, width)

def mapped.count(+proj: Cap.Projection, xs: List<&2, R.Th>) ->
    {Same.count(Cap.threads(proj, xs)) == Same.count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +tail}:
      %Equal.sym(Nat, Same.count(Cap.threads(proj, tail)), Same.count(tail), mapped.count(proj, tail)) :
        {1n+_ == 1n+Same.count(tail) : Nat}
      {==}

def round(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32,
    +i: U32, +w: U32, +d: U32, +dw: U32, +p: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +flag: Bool, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +depth: Nat,
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(Buffer.fuel(Live.Engine(fix)), lim),
    +last: U32, +lastEq: {last == R.seed.id() : U32}, +fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    +dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), +capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    +inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, +ascii: N.lt(U32.to_nat(c), 128n),
    live: N.lt(U32.to_nat(row), U32.to_nat(Cold.count(snap))), max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    +named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, Cold.rows(snap), row) : R.Sk},
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    hd: N.lt(depth, 32n), os: A.Shape(R.Th, depth, Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs), base, 0)), ss: A.Shape(R.Th, depth, spare),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))), +width: State.FirstRoom(Warm.start(fix), L.pow2(depth)),
    reserve: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(depth)), +code: Refine.Code(Live.Engine(fix)), +tags: Refine.Tags(Live.Engine(fix)),
    cover: First.RootCover(Warm.start(fix), Warm.program(fix), Some{Chr{d}}),
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, Some{Chr{d}}),
    off: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    on: {Pick.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    empty: {Array.get(R.Tr, T.reify(R.Tr, Cold.table(snap)), Col.offset(row, c)) == (T.reify(R.Tr, Cold.table(snap)), R.TrNo{}) : Array<R.Tr> & R.Tr},
    vm: {R.ar.vm(Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) ==
      (Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best}), Resume.mapped(fix, R.Vm{h <> xs, best})) : R.Ar & R.Vm},
    cursor: Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    bounds: Input.Bound(Loop.source(fix)), pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, Cold.table(snap), ix, Cold.count(snap), row, i, R.Dc{c, w},
      Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best}), flag)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +cd} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +st = {R.Vm{h <> xs, best} : R.Vm}
  +dc = {R.Dc{d, dw} : R.Dc}
  +whole = Loop.whole(k)
  +proj = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +mapped = Cap.threads(proj, h <> xs)
  +mb = Cap.best(proj, best)
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +room = L.pow2(depth)
  +rowFit = N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(cap), L.pow2(cd), Word.lt.nat(row, cap, inside), capFit)
  +rowEq = Hit.row(row, c, cd, dep, rowFit, ascii)
  +short = N.lt_of_le_of_lt(cd, Nat.add(cd, 7n), 32n, N.le_add_right(cd, 7n), dep)
  exact = Equal.trans(R.Sk, R.vm.key(Resume.mapped(k, st)), R.vm.key(st), T.read(R.Sk, rows, row), Replay.key(whole, st), named)
  mappedFit : N.le(Same.count(mapped), U32.to_nat(last)) =
    (%Equal.sym(Nat, Same.count(mapped), Same.count(h <> xs), mapped.count(proj, h <> xs)) : N.le(_, U32.to_nat(last)); fit)
  facts : Offset.runtime(rows, tab, n, hist, cd, cap, env, ix, row, c, T.reify(U32, Packed.tree(whole)), j, dc, whole, h <> xs, best,
    init, start, q, Ar.filled(mapped, base, 0), spare, used, depth, mb) =
      Offset.round(rows, tab, n, hist, cd, cap, env, ix, row, c, Packed.tree(whole), j, dc, whole, h <> xs, best, init, start, q,
        Ar.filled(mapped, base, 0), spare, used, depth, mb, lim, short, capFit, rowEq, ascii, live, exact, ready,
        Buffer.reserve(start, env, mapped, mb, c, Some{Chr{d}}, room, last, lastEq, mappedFit, code, first.room(start, env, room, first, width)),
        reserve, hd, os, ss, eq, fuelFit, off)
  scalar : {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(k), p, st) ==
    Pike.ref(SCon{Chr{d}, tail}, Loop.runner(k), q, Warm.next(env, st, c, q, init, start, dc)) : Warm.LiveAnswer()} =
      Warm.scalar(k, tail, c, d, dw, p, h <> xs, best, st, last, lastEq, fit, code, tags, cover, seed, {==})
  Cold.step(f, k, before, hist, ix, row, c, i, w, dc, p, SCon{Chr{d}, tail}, h <> xs, best, st, flag, base, spare, used, depth,
    last, lastEq, fit, rowEq, scalar, dec, on, empty, vm, facts,
    below(f, k, before, hist, row, c, j, d, dw, q, SCon{Chr{d}, tail}, h, xs, best, Warm.existing(k, base, spare, used, depth, st),
      room, last, lastEq, fit, width, cursor, {==}, code, tags, bounds, dep, capFit, inside, max, named, pike, goal))
