import Base
import ./capture-burst-proof.bend as Burst
import ./capture-burst-drive-proof.bend as Drive
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-array-proof.bend as Ar
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-resume-proof.bend as Snap
import ./capture-cold-round-proof.bend as Buffer
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-cold-resume-proof.bend as Cold
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-lookup-proof.bend as Lookup
import ./capture-loop-live-frame-proof.bend as Frame
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-same-resume-proof.bend as SameResume
import ./capture-loop-state-proof.bend as State
import ./capture-loop-terminal-proof.bend as Term
import ./capture-loop-warm-resume-proof.bend as Hot
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./capture-same-proof.bend as Same
import ./capture-spin-proof.bend as Spin
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ./dfa-first-proof.bend as First
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def same.below(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    -ar: R.Ar, +st: R.Vm, +room: Nat, ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    names: Induct.Named(st, snap, row), goal: Induct.Goal(f, fix),
    keep: Buffer.ready(ar, R.QLive{ar}, Resume.mapped(fix, st), room, hist, Live.Engine(fix)) & Idle.Active(Warm.start(fix), R.QLive{ar})) ->
    Live.Below(f, fix, Snap.table(snap), ix, Snap.count(snap), row, ar, st):
  (loaded, active) = keep
  SameResume.below(f, fix, snap, hist, ix, row, ar, st, room, ready, loaded, active, names, goal)

def identity(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +w: U32, +c: U32, +d: U32, +dw: U32, +p: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +depth: Nat,
    +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    named: {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, Snap.rows(snap), row) : R.Sk}, names: Induct.Named(R.Vm{h <> xs, best}, snap, row),
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n),
    capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    +ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    hit: Spin.CellHit(Snap.table(snap), row, Live.CacheCap(fix), c),
    status: {R.qa.status(Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) == R.QLive{Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})} : R.Qst},
    hd: N.lt(depth, 32n), os: A.Shape(R.Th, depth, base), ss: A.Shape(R.Th, depth, spare),
    size: {U32.to_nat(used) == Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs)) : Nat},
    space: N.le(Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs)), L.pow2(depth)),
    first: State.FirstRoom(Warm.start(fix), L.pow2(depth)), reserve: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(depth)),
    cursor: Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    bounds: Input.Bound(Loop.source(fix)), goal: Induct.Goal(f, fix)) ->
    {Live.once(f, fix, Snap.table(snap), ix, Snap.count(snap), row, (i + w : U32), c, Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +cd} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (budget, (valid, (at, (rd, aligned)))) = cursor
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +st = {R.Vm{h <> xs, best} : R.Vm}
  -ar = Warm.existing(k, base, spare, used, depth, st)
  +room = L.pow2(depth)
  -q : R.Qst = R.QLive{ar}
  keep = State.kept(Resume.mapped(k, st), ar, q, start, hist, env, room, first, reserve,
    ({==}, (depth, base, spare, used, {==}, hd, space, size, os, ss, N.le_refl(room))))
  Live.round(f, k, rows, tab, ix, n, row, hist, i, w, c, d, dw, ar, tail, p, h <> xs, best, st, last, lastEq, fit, named, code, tags,
    dep, capFit, Cold.sound(before, hist, cd, cap, ix, env, ready), hit, status, {==}, budget, valid, bounds, at, rd, aligned,
    same.below(f, k, before, hist, ix, row, ar, st, room, ready, names, goal, keep))

def use(tr: R.Tr, +f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +w: U32, +c: U32, +d: U32, +dw: U32, +p: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +depth: Nat,
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(Buffer.fuel(Live.Engine(fix)), lim),
    +last: U32, +lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(h <> xs), U32.to_nat(last)),
    names: Induct.Named(R.Vm{h <> xs, best}, snap, row),
    named: N.lt(U32.to_nat(row), U32.to_nat(Snap.count(snap))) & {R.vm.key(R.Vm{h <> xs, best}) == T.read(R.Sk, Snap.rows(snap), row) : R.Sk},
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n),
    capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))), max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    status: {R.qa.status(Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) == R.QLive{Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})} : R.Qst},
    hd: N.lt(depth, 32n), os: A.Shape(R.Th, depth, base), ss: A.Shape(R.Th, depth, spare),
    filled: A.Shape(R.Th, depth, Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs), base, 0)),
    size: {U32.to_nat(used) == Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs)) : Nat},
    space: N.le(Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs)), L.pow2(depth)),
    +first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    width: State.FirstRoom(Warm.start(fix), L.pow2(depth)), reserve: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(depth)),
    off: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, byte: {U32.is_lt(c, 128) == True{} : Bool},
    on: {Pick.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    stored: {T.read(R.Tr, Snap.table(snap), Col.offset(row, c)) == tr : R.Tr},
    read: {Array.get(R.Tr, T.reify(R.Tr, Snap.table(snap)), Col.offset(row, c)) == (T.reify(R.Tr, Snap.table(snap)), tr) : Array<R.Tr> & R.Tr},
    entry: Cache.Entry(tr, Snap.rows(snap), Snap.count(snap), Live.Engine(fix), row, c), keep: Capacity.Fits(tr, L.pow2(depth)),
    vm: {R.ar.vm(Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) ==
      (Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best}), Resume.mapped(fix, R.Vm{h <> xs, best})) : R.Ar & R.Vm},
    cursor: Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    bounds: Input.Bound(Loop.source(fix)), pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Live.once(f, fix, Snap.table(snap), ix, Snap.count(snap), row, (i + w : U32), c, Warm.existing(fix, base, spare, used, depth, R.Vm{h <> xs, best})) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  match tr fix snap:
    case R.TrNo{} Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +cd} Cache.Snapshot{+rows, +tab, +n}:
      (live, key) = named
      +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
      +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
      +next = {Some{Chr{d}} : Maybe<&2, Char>}
      +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
      +prefix = (p + 1 : U32)
      Cold.round(f, k, before, hist, ix, row, c, i, w, d, dw, p, tail, h, xs, best, base, spare, used, depth,
        lim, eq, fuelFit, last, lastEq, fit, dep, capFit, inside, Word.lt.nat(c, 128, byte), live, max, key, ready, hd, filled, ss,
        first, width, reserve, code, tags, Burst.cover(start, prog, fuel, next, first),
        First.seed.close(start, prog, fuel, prefix, Some{Chr{c}}, next, any, init, Burst.cover(start, prog, fuel, next, first)),
        off, dec, on, read, vm, cursor, bounds, pike, goal)
    case R.TrSame{} Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +cd} Cache.Snapshot{+rows, +tab, +n}:
      (_, key) = named
      +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
      identity(f, k, Cache.Snapshot{rows, tab, n}, hist, ix, row, i, w, c, d, dw, p, tail, h, xs, best, base, spare, used,
        depth, last, lastEq, fit, key, names, code, tags, dep, capFit, ready, (byte, (inside, stored)), status,
        hd, os, ss, size, space, width, reserve, cursor, bounds, goal)
    case R.Tr{+actual, +hit, +ops, +fresh} Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +cd} Cache.Snapshot{+rows, +tab, +n}:
      (_, key) = named
      +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
      +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
      +next = {Some{Chr{d}} : Maybe<&2, Char>}
      +prefix = (p + 1 : U32)
      Hot.round(f, k, rows, tab, ix, n, row, c, actual, hit, ops, fresh, i, w, d, dw, p, tail, h <> xs, best, base, spare,
        used, depth, hist, size, hd, os, ss, space, last, lastEq, fit, code, tags, Burst.cover(start, prog, fuel, next, first),
        First.seed.close(start, prog, fuel, prefix, Some{Chr{c}}, next, any, init, Burst.cover(start, prog, fuel, next, first)),
        key, off, dec, on, read, entry, keep, ready, cursor, width, reserve, goal)

def cached(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +w: U32, +c: U32, +d: U32, +dw: U32, +p: U32, +tail: String, +h: R.Th, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +flag: Bool, -ar: R.Ar, -q: R.Qst,
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(Buffer.fuel(Live.Engine(fix)), lim),
    +last: U32, +lastEq: {last == R.seed.id() : U32}, +max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(last)),
    +names: Induct.Named(R.Vm{h <> xs, best}, snap, row),
    +dep: N.lt(Nat.add(Live.Depth(fix), 7n), 32n), +capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    +ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    +code: Refine.Code(Live.Engine(fix)), +tags: Refine.Tags(Live.Engine(fix)), +first: Idle.FirstSet(Warm.start(fix), Warm.program(fix), Buffer.fuel(Live.Engine(fix))),
    off: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    +inside: {U32.is_lt(row, Live.CacheCap(fix)) == True{} : Bool}, +byte: {U32.is_lt(c, 128) == True{} : Bool},
    on: {Pick.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    cursor: Induct.Cursor(f, Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    frame: Frame.Ready(fix, hist, h, xs, best, ar, q, last),
    +bounds: Input.Bound(Loop.source(fix)), pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), goal: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, R.Dc{c, w}, q, flag)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, R.Vm{h <> xs, best}) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +cd} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (+a, +b, +used, +depth, +eqAr, eqQ, hd, size, space, os, filled, ss, status, +fit, width, +reserve, vm) = frame
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, cd} : Loop.Fixed}
  +before = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +st = {R.Vm{h <> xs, best} : R.Vm}
  +s = {SCon{Chr{c}, SCon{Chr{d}, tail}} : String}
  +room = L.pow2(depth)
  -physical = Warm.existing(k, a, b, used, depth, st)
  %Equal.sym(R.Qst, q, R.QLive{ar}, eqQ) :
    {Loop.iterate(1n+f, k, Term.qa(k, before, ix, row, i, R.Dc{c, w}, _, flag)) == Loop.model(k, s, p, st) : Input.Answer()}
  %Equal.sym(R.Ar, ar, physical, eqAr) :
    {Loop.iterate(1n+f, k, Term.qa(k, before, ix, row, i, R.Dc{c, w}, R.QLive{_}, flag)) == Loop.model(k, s, p, st) : Input.Answer()}
  Lookup.apply(rows, tab, n, env, row, c, room,
    {Loop.iterate(1n+f, k, Live.live(k, tab, ix, n, row, i, R.Dc{c, w}, physical, flag)) == Loop.model(k, s, p, st) : Input.Answer()},
    Lookup.read(rows, tab, n, hist, env, row, c, cd, cap, room, dep, capFit, inside, byte, Cold.sound(before, hist, cd, cap, ix, env, ready), reserve),
    tr => stored => read => entry => keep =>
      Drive.cached(f, k, rows, tab, ix, n, row, c, i, w, p, d, dw, tail, h, xs, best, physical, flag, tr, dec, on, read, entry, bounds,
        (off, cursor), known => test => Burst.certify(tr, k, h, xs, best, c, rows, n, row, last, lastEq, fit, code, tags, first, inside, max,
          Burst.right(U32.to_nat(row), U32.to_nat(n), R.vm.key(st), T.read(R.Sk, rows, row),
            Term.row.cert(rows, n, row, cap, R.vm.key(st), inside, (%lastEq : N.le(U32.to_nat(cap), U32.to_nat(_)); max), names)), known, test),
        rd => mark => at => step => pos => next => size2 => rest => decoded => offset => moved =>
          use(tr, f, k, before, hist, ix, row, at, step, c, next, size2, pos, rest, h, xs, best, a, b, used, depth,
            lim, eq, fuelFit, last, lastEq, fit, names,
            Term.row.cert(rows, n, row, cap, R.vm.key(st), inside, (%lastEq : N.le(U32.to_nat(cap), U32.to_nat(_)); max), names),
            code, tags, dep, capFit, max, ready, status, hd, os, ss, filled, size, space, first, width, reserve, offset, decoded, inside, byte,
            Live.eligible(c, row, cap, next, size2, byte, inside), stored, rd, mark, keep,
            (%eqAr : {R.ar.vm(_) == (_, Resume.mapped(k, st)) : R.Ar & R.Vm}; vm), moved, bounds, pike, goal)))
