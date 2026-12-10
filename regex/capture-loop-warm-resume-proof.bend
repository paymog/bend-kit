import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-learn-proof.bend as Learn
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-state-proof.bend as State
import ./capture-loop-warm-key-proof.bend as Key
import ../lemmas/array.bend as T
import ./dfa-first-proof.bend as First
import ./capture-replay-offset-proof.bend as Offset
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./capture-same-proof.bend as Same
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ./pike-skip-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def run(+f: Nat, +fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History,
    +ix: R.Trie<List<&2, R.Ix>>, +dst: U32, +j: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +room: Nat, -ar: R.Ar,
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, dc), key: Induct.NamedAt(st, rows, n, dst),
    state: Cold.ready(ar, R.qa.status(ar), Resume.mapped(fix, st), room, hist, Live.Engine(fix)) & Idle.Active(Warm.start(fix), R.qa.status(ar)),
    goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, Warm.qa(fix, tab, ix, n, dst, j, dc, ar)) == Loop.model(fix, s, p, st) : Input.Answer()}:
  (buffer, active) = state
  Dispatch.cached(f, fix, Cache.Snapshot{rows, tab, n}, hist, ix, dst, s, p, j, dc, st, ar, R.qa.status(ar), room, False{}, cursor,
    buffer, active, ready, key, goal)

def after(+f: Nat, fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History,
    +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, +j: U32, +d: U32, +dw: U32, +p: U32, +s: String, +st: R.Vm, +last: U32, +room: Nat,
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, R.Dc{d, dw}), fit: N.le(Learn.vm.count(st), U32.to_nat(last)),
    named: {R.vm.key(st) == T.read(R.Sk, rows, row) : R.Sk},
    first: State.FirstRoom(Warm.start(fix), room), reserve: Capacity.Reserves(hist, Live.Engine(fix), room), goal: Induct.Goal(f, fix),
    +dst: U32, -ar: R.Ar,
    target: Cache.Target(rows, n, Live.Engine(fix), T.read(R.Sk, rows, row), c, dst),
    loaded: Entry.loaded(Resume.mapped(fix, Warm.next(Live.Engine(fix), st, c, p, Live.Init(fix), Warm.start(fix), R.Dc{d, dw})), ar, R.qa.status(ar), room)) ->
    {Loop.iterate(f, fix, Warm.qa(fix, tab, ix, n, dst, j, R.Dc{d, dw}, ar)) ==
      Loop.model(fix, s, p, Warm.next(Live.Engine(fix), st, c, p, Live.Init(fix), Warm.start(fix), R.Dc{d, dw})) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +out = Warm.next(env, st, c, p, init, start, R.Dc{d, dw})
  run(f, k, rows, tab, n, hist, ix, dst, j, R.Dc{d, dw}, p, s, out, room, ar, ready, cursor,
    Key.replay(rows, n, T.read(R.Sk, rows, row), dst, prog, fuel, slots, any, st, c, d, p, init, start, last, out, fit, {==}, named, target),
    State.kept(Resume.mapped(k, out), ar, R.qa.status(ar), start, hist, env, room, first, reserve, loaded), goal)

def below(+f: Nat, +fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +hist: Cache.History,
    +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32, +j: U32, +d: U32, +dw: U32, +p: U32, +s: String, +st: R.Vm, +last: U32, +room: Nat,
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, j, R.Dc{d, dw}), fit: N.le(Learn.vm.count(st), U32.to_nat(last)),
    named: {R.vm.key(st) == T.read(R.Sk, rows, row) : R.Sk},
    first: State.FirstRoom(Warm.start(fix), room), reserve: Capacity.Reserves(hist, Live.Engine(fix), room), goal: Induct.Goal(f, fix)) ->
    Warm.Below(f, fix, rows, tab, ix, n, row, c, j, R.Dc{d, dw}, p, s, Warm.next(Live.Engine(fix), st, c, p, Live.Init(fix), Warm.start(fix), R.Dc{d, dw}), room):
  after(f, fix, rows, tab, n, hist, ix, row, c, j, d, dw, p, s, st, last, room, ready, cursor, fit, named, first, reserve, goal)

def round(+f: Nat, +fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32,
    +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, +i: U32, +w: U32, +d: U32, +dw: U32, +p: U32, +tail: String,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +spin: Bool,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +depth: Nat, +hist: Cache.History,
    size: {U32.to_nat(count) == Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs)) : Nat}, hd: N.lt(depth, 32n),
    os: A.Shape(R.Th, depth, base), ss: A.Shape(R.Th, depth, spare),
    room: N.le(Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs)), L.pow2(depth)),
    +last: U32, lastEq: {last == R.seed.id() : U32}, +fit: N.le(Same.count(xs), U32.to_nat(last)),
    +code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), cover: First.RootCover(Warm.start(fix), Warm.program(fix), Some{Chr{d}}),
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, Some{Chr{d}}),
    +named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    pos: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    on: {Pick.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.Tr{actual, hit, ops, fresh}) : Array<R.Tr> & R.Tr},
    known: Cache.Entry(R.Tr{actual, hit, ops, fresh}, rows, n, Live.Engine(fix), row, c), reserve: Capacity.Fits(R.Tr{actual, hit, ops, fresh}, L.pow2(depth)),
    ready: Round.Ready(Cache.Snapshot{rows, tab, n}, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    cursor: Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    first: State.FirstRoom(Warm.start(fix), L.pow2(depth)), history: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(depth)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, Warm.existing(fix, base, spare, count, depth, R.Vm{xs, best}), spin)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{xs, best}) : Input.Answer()}:
  +st = {R.Vm{xs, best} : R.Vm}
  +key = R.vm.key(st)
  +projected = R.vm.key(Resume.mapped(fix, st))
  Warm.round(f, fix, rows, tab, ix, n, row, c, actual, hit, ops, fresh, i, w, d, dw, p, tail, xs, best, st, spin, base, spare,
    count, depth, size, hd, os, ss, room, last, lastEq, fit, code, tags, cover, seed, {==},
    Equal.trans(R.Sk, projected, key, T.read(R.Sk, rows, row), Offset.key(Loop.whole(fix), st), named), pos, dec, on, rd, known, reserve,
    below(f, fix, rows, tab, n, hist, ix, row, c, (i + w : U32), d, dw, (p + 1 : U32), SCon{Chr{d}, tail}, st, last, L.pow2(depth),
      ready, cursor, fit, named, first, history, goal))
