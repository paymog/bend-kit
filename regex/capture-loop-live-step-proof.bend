import Base
import ./capture-burst-proof.bend as Burst
import ./capture-burst-drive-proof.bend as Drive
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Buffer
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-cache-branch-proof.bend as Cached
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-live-frame-proof.bend as Frame
import ./capture-loop-lookup-proof.bend as Lookup
import ./capture-loop-real-branch-proof.bend as Real
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-terminal-proof.bend as Term
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-first-proof.bend as First
import ../encoding/utf8-arithmetic-proof.bend as Word
import ./pike-skip-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type Bounds<-fix: Loop.Fixed, -lim: Nat, -last: U32> is Data:
  Bounds{input: Input.Bound(Loop.source(fix)), depth: N.lt(Nat.add(Live.Depth(fix), 7n), 32n),
    cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))), max: {U32.is_le(Live.CacheCap(fix), last) == True{} : Bool},
    sentinel: {last == R.seed.id() : U32}, limit: {lim == L.pow2(31n) : Nat}, fuel: N.lt(Buffer.fuel(Live.Engine(fix)), lim),
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix))}

def seed(fix: Loop.Fixed, +p: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix)))) -> Pike.SeedOK(Loop.runner(fix), p, prev, next):
  Loop.Fixed{_, Cache.Machine{+prog, +fuel, _, +any}, +init, +start, _, _, _, _} = fix
  First.seed.close(start, prog, fuel, p, prev, next, any, init, Burst.cover(start, prog, fuel, next, first))

def Answer(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +c: U32, +w: U32, +p: U32, +s: String, +st: R.Vm, -q: R.Qst, +flag: Bool) -> Type:
  {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, R.Dc{c, w}, q, flag)) ==
    Loop.model(fix, SCon{Chr{c}, s}, p, st) : Input.Answer()}

def plain(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +w: U32, +c: U32, +p: U32, +s: String, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +flag: Bool, -ar: R.Ar, -q: R.Qst, +lim: Nat, +last: U32,
    cfg: Bounds<fix, lim, last>, ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    frame: Frame.Ready(fix, hist, h, xs, best, ar, q, last),
    offset: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>}, +off: {Pick.test(c, row, Live.CacheCap(fix), dc) == False{} : Bool},
    cursor: Induct.Cursor(f, Loop.source(fix), s, (p + 1 : U32), (i + w : U32), dc),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    Answer(f, fix, snap, ix, row, i, c, w, p, s, R.Vm{h <> xs, best}, q, flag):
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +capacity, +cd} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  Bounds{_, dep, cap, max, lastEq, limEq, fuel, first, _, _} = cfg
  (+a, +b, +used, +d, +eqAr, eqQ, hd, _, _, _, filled, ss, _, _, width, reserve, vm) = frame
  (budget, (valid, (at, (+read, aligned)))) = cursor
  +k = {Loop.Fixed{src, env, init, start, lead, asc, capacity, cd} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +st = {R.Vm{h <> xs, best} : R.Vm}
  -physical = Warm.existing(k, a, b, used, d, st)
  upper : {U32.is_le(capacity, R.seed.id()) == True{} : Bool} = (%lastEq : {U32.is_le(capacity, _) == True{} : Bool}; max)
  %Equal.sym(R.Qst, q, R.QLive{ar}, eqQ) : Answer(f, k, before, ix, row, i, c, w, p, s, st, _, flag)
  %Equal.sym(R.Ar, ar, physical, eqAr) : Answer(f, k, before, ix, row, i, c, w, p, s, st, R.QLive{_}, flag)
  %Equal.sym(Input.Answer(), Loop.iterate(1n+f, k, Live.live(k, tab, ix, n, row, i, R.Dc{c, w}, physical, flag)),
    Live.once(f, k, tab, ix, n, row, (i + w : U32), c, physical), Drive.plain(f, k, tab, ix, n, row, c, i, w, dc, physical, flag, read, off)) :
    {_ == Loop.model(k, SCon{Chr{c}, s}, p, st) : Input.Answer()}
  Real.step(f, k, before, hist, ix, row, c, p, i, w, dc, s, h <> xs, best, a, b, used, d, lim,
    N.lt_of_le_of_lt(cd, Nat.add(cd, 7n), 32n, N.le_add_right(cd, 7n), dep), cap,
    upper, ready, hd, filled, ss, limEq, fuel, offset, off, head,
    seed(k, (p + 1 : U32), Some{Chr{c}}, String.get(s, 0n), first), read,
    (budget, (valid, (at, (read, aligned)))), width, reserve, (%eqAr : {R.ar.vm(_) == (_, Resume.mapped(k, st)) : R.Ar & R.Vm}; vm), pike, goal)

def end.off(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def dispatch(eligible: Bool, s: String, +f: Nat, fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +row: U32, +i: U32, +w: U32, +c: U32, +p: U32, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +flag: Bool, -ar: R.Ar, -q: R.Qst, +lim: Nat, +last: U32,
    cfg: Bounds<fix, lim, last>, ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    names: Induct.Named(R.Vm{h <> xs, best}, snap, row),
    frame: Frame.Ready(fix, hist, h, xs, best, ar, q, last),
    offset: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32}, head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    guard: {Pick.test(c, row, Live.CacheCap(fix), dc) == eligible : Bool},
    cursor: Induct.Cursor(f, Loop.source(fix), s, (p + 1 : U32), (i + w : U32), dc),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    Answer(f, fix, snap, ix, row, i, c, w, p, s, R.Vm{h <> xs, best}, q, flag):
  match eligible s fix:
    case False{} +rest k:
      plain(f, k, snap, hist, ix, row, i, w, c, p, rest, dc, h, xs, best, flag, ar, q, lim, last, cfg, ready, frame, offset, head, guard, cursor, pike, goal)
    case True{} SNil{} Loop.Fixed{Input.Source{+whole, +len, +top}, +env, +init, +start, +lead, +asc, +cap, +cd}:
      (_, (_, (_, (_, same)))) = cursor
      +k = {Loop.Fixed{Input.Source{whole, len, top}, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
      +test = Pick.test(c, row, cap, dc)
      Empty.absurd(Answer(f, k, snap, ix, row, i, c, w, p, SNil{}, R.Vm{h <> xs, best}, q, flag), B.false_ne_true()(
        Equal.trans(Bool, False{}, test, True{}, Equal.sym(Bool, test, False{},
          (%Equal.sym(R.Dc, dc, R.DEnd{}, same) : {Pick.test(c, row, cap, _) == False{} : Bool};
            end.off(U32.is_lt(c, 128) && U32.is_lt(row, cap)))), guard)))
    case True{} SCon{Chr{+d}, +tail} Loop.Fixed{Input.Source{+whole, +len, +top}, +env, +init, +start, +lead, +asc, +cap, +cd}:
      Bounds{bound, dep, fit, max, leq, eq, fuel, first, code, tags} = cfg
      (budget, (valid, (at, (+read, (+dw, (+same, next)))))) = cursor
      +k = {Loop.Fixed{Input.Source{whole, len, top}, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
      +decoded = {R.Dc{d, dw} : R.Dc}
      +test : {Pick.test(c, row, cap, decoded) == True{} : Bool} = (%same : {Pick.test(c, row, cap, _) == True{} : Bool}; guard)
      Lookup.columns(c, row, cap, d, dw,
        Answer(f, k, snap, ix, row, i, c, w, p, SCon{Chr{d}, tail}, R.Vm{h <> xs, best}, q, flag), test,
        byte => inside =>
          Cached.cached(f, k, snap, hist, ix, row, i, w, c, d, dw, p, tail, h, xs, best, flag, ar, q,
            lim, eq, fuel, last, leq, Word.le.nat(cap, last, max), names, dep, fit, ready, code, tags, first, offset,
            (%same : Input.Read(Loop.source(k), (i + w : U32), _); read), inside, byte, test,
            (budget, (valid, (at, ((%same : Input.Read(Loop.source(k), (i + w : U32), _); read), (dw, ({==}, next)))))),
            frame, bound, pike, goal))

def moved(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +row: U32, +i: U32, +c: U32, +p: U32, +s: String, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +flag: Bool, -ar: R.Ar, -q: R.Qst, +lim: Nat, +last: U32,
    cfg: Bounds<fix, lim, last>, ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    names: Induct.Named(R.Vm{h <> xs, best}, snap, row), frame: Frame.Ready(fix, hist, h, xs, best, ar, q, last),
    moved: Induct.Moved(f, Loop.source(fix), s, c, p, i, dc),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) ==
      Loop.model(fix, SCon{Chr{c}, s}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  (+w, (same, (+next, (cursor, (_, (off, head)))))) = moved
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  %Equal.sym(R.Dc, dc, R.Dc{c, w}, same) :
    {Loop.iterate(1n+f, k, Term.qa(k, snap, ix, row, i, _, q, flag)) ==
      Loop.model(k, SCon{Chr{c}, s}, p, R.Vm{h <> xs, best}) : Input.Answer()}
  dispatch(Pick.test(c, row, cap, next), s, f, k, snap, hist, ix, row, i, w, c, p, next, h, xs, best,
    flag, ar, q, lim, last, cfg, ready, names, frame, off, head, {==}, cursor, pike, goal)

def bounds(+fix: Loop.Fixed, +lim: Nat, +last: U32, cfg: Bounds<fix, lim, last>) -> Input.Bound(Loop.source(fix)):
  Bounds{input, _, _, _, _, _, _, _, _, _} = cfg
  input

def round(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +row: U32, +i: U32, +c: U32, +p: U32, +s: String, +dc: R.Dc, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +flag: Bool, -ar: R.Ar, -q: R.Qst, +room: Nat, +lim: Nat, +last: U32,
    +cfg: Bounds<fix, lim, last>, ready: Induct.Ready(fix, snap, hist, ix, row, R.Vm{h <> xs, best}, ar, q, room),
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SCon{Chr{c}, s}, p, i, dc),
    max: (@n:U32 -> N.le(U32.to_nat(n), U32.to_nat(last))),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) ==
      Loop.model(fix, SCon{Chr{c}, s}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  (cache, ((loaded, reserve), (active, names))) = ready
  moved(f, fix, snap, hist, ix, row, i, c, p, s, dc, h, xs, best, flag, ar, q, lim, last, cfg, cache, names,
    Frame.pack(fix, hist, h, xs, best, ar, q, room, last, loaded, reserve, active, max),
    Induct.move(f, Loop.source(fix), s, c, p, i, dc, bounds(fix, lim, last, cfg), cursor), pike, goal)
