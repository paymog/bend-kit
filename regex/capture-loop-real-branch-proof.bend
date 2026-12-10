import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Packed
import ./capture-array-proof.bend as Ar
import ./capture-cache-round-proof.bend as Round
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Pick
import ./dfa-array-proof.bend as A
import ./pike-skip-proof.bend as Pike
import ./capture-cold-resume-proof.bend as Snap
import ./capture-idle-step-proof.bend as Loop
import ./capture-intern-proof.bend as Intern
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-terminal-proof.bend as Term
import ./capture-real-offset-proof.bend as Offset
import ./capture-real-resume-proof.bend as Real
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-idle-cache-proof.bend as Idle
import ./capture-loop-state-proof.bend as State

def continued(flag: Bool, +st: R.Vm, -old: R.Ar, -q: R.Qst, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +room: Nat, +hist: Cache.History, +env: Cache.Machine,
    first: State.FirstRoom(start, room), reserve: Capacity.Reserves(hist, env, room), load: Entry.From(flag, st, old, q, init, room)) ->
    Cold.Continue(flag, old, q, st, init, room, hist, env) & Idle.Active(start, q):
  match flag:
    case False{}:
      +plain : {q == R.QPlain{st} : R.Qst} = load
      (plain, (%Equal.sym(R.Qst, q, R.QPlain{st}, plain) : Idle.Active(start, _); Idle.plain(start, st)))
    case True{}:
      State.kept(st, R.ar.reset(st, old, init), q, start, hist, env, room, first, reserve, load)

def interned(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, ik: R.Ik,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar, +room: Nat,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    retained: Intern.Retained(snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ik, R.vm.key(Resume.mapped(fix, st))),
    first: State.FirstRoom(Warm.start(fix), room), reserve: Capacity.Reserves(hist, Live.Engine(fix), room),
    loaded: Entry.From(U32.is_lt(R.ik.id(ik), Live.CacheCap(fix)), Resume.mapped(fix, st), old,
      Resume.phase(U32.is_lt(R.ik.id(ik), Live.CacheCap(fix)), fix, st, old), Resume.init(fix), room),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, R.qa.from(Resume.rq(fix, snap, ik, i, dc, st), old, Resume.init(fix), Live.CacheCap(fix))) ==
      Loop.model(fix, s, p, st) : Input.Answer()}:
  R.Ik{+ix, +n, +row} = ik
  +k = {R.Ik{ix, n, row} : R.Ik}
  +flag = U32.is_lt(row, Live.CacheCap(fix))
  +vm = Resume.mapped(fix, st)
  -q = Resume.phase(flag, fix, st, old)
  Resume.restored(f, fix, snap, hist, k, s, p, i, dc, st, old, room, max, cursor, retained,
    continued(flag, vm, old, q, Resume.init(fix), Warm.start(fix), room, Cache.Grew{hist, snap}, Live.Engine(fix), first, reserve, loaded),
    pike, below)

def interned.load(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, ik: R.Ik,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar, +room: Nat,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    retained: Intern.Retained(snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ik, R.vm.key(Resume.mapped(fix, st))),
    first: State.FirstRoom(Warm.start(fix), room), reserve: Capacity.Reserves(hist, Live.Engine(fix), room),
    loaded: Entry.From(U32.is_lt(Entry.row(Resume.rq(fix, snap, ik, i, dc, st)), Live.CacheCap(fix)), Resume.mapped(fix, st), old,
      Entry.status(R.qa.from(Resume.rq(fix, snap, ik, i, dc, st), old, Resume.init(fix), Live.CacheCap(fix))), Resume.init(fix), room),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, R.qa.from(Resume.rq(fix, snap, ik, i, dc, st), old, Resume.init(fix), Live.CacheCap(fix))) ==
      Loop.model(fix, s, p, st) : Input.Answer()}:
  R.Ik{+ix, +n, +row} = ik
  interned(f, fix, snap, hist, R.Ik{ix, n, row}, s, p, i, dc, st, old, room, max, cursor, retained, first, reserve, loaded, pike, below)

def qa(use: Bool, +fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +i: U32, +dc: R.Dc, +st: R.Vm, old: R.Ar) -> R.Qa:
  Cache.Snapshot{_, tab, n} = snap
  +cap = Live.CacheCap(fix)
  R.qa.from(R.rq.real(use, T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, n, i, dc, Resume.mapped(fix, st), cap),
    old, Resume.init(fix), cap)

def full(+fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +i: U32, +dc: R.Dc, +st: R.Vm, -old: R.Ar,
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id()))) ->
    {qa(False{}, fix, snap, ix, i, dc, st, old) ==
      Term.qa(fix, snap, ix, R.seed.id(), i, dc, R.QPlain{Resume.mapped(fix, st)}, False{}) : R.Qa}:
  Cache.Snapshot{+rows, +tab, +n} = snap
  +cap = Live.CacheCap(fix)
  +s = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  %Equal.sym(Bool, U32.is_lt(R.seed.id(), cap), False{}, Word.not.lt(R.seed.id(), cap, Word.u32.le(cap, R.seed.id(), max))) :
    {Term.qa(fix, s, ix, R.seed.id(), i, dc, Resume.phase(_, fix, st, old), False{}) ==
      Term.qa(fix, s, ix, R.seed.id(), i, dc, R.QPlain{Resume.mapped(fix, st)}, False{}) : R.Qa}
  {==}

def resumed(use: Bool, +f: Nat, +fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +d: Nat,
    +max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    first: State.FirstRoom(Warm.start(fix), L.pow2(d)), reserve: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(d)),
    cert: Offset.After(use, snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ix,
      T.reify(U32, Packed.tree(Loop.whole(fix))), i, dc, Resume.mapped(fix, st), Resume.init(fix), base, spare, used, best, d),
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, qa(use, fix, snap, ix, i, dc, st, Cold.old.buffer(base, spare, used, d, best))) ==
      Loop.model(fix, s, p, st) : Input.Answer()}:
  match use snap:
    case False{} Cache.Snapshot{+rows, +tab, +n}:
      +ss = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
      -ar = Cold.old.buffer(base, spare, used, d, best)
      -from = qa(False{}, fix, ss, ix, i, dc, st, ar)
      -to = Term.qa(fix, ss, ix, R.seed.id(), i, dc, R.QPlain{Resume.mapped(fix, st)}, False{})
      Equal.trans(Input.Answer(), Loop.iterate(f, fix, from), Loop.iterate(f, fix, to), Loop.model(fix, s, p, st),
        Equal.cong(R.Qa, Input.Answer(), x => Loop.iterate(f, fix, x), from, to, full(fix, ss, ix, i, dc, st, ar, max)),
        Dispatch.plain(f, fix, ss, ix, R.seed.id(), s, p, i, dc, st, False{}, cursor, pike))
    case True{} Cache.Snapshot{+rows, +tab, +n}:
      ((_, (_, (_, retained))), loaded) = cert
      +ss = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
      +ik = R.intern(ix, n, Live.CacheCap(fix), R.vm.key(Resume.mapped(fix, st)))
      interned.load(f, fix, ss, hist, ik, s, p, i, dc, st, Cold.old.buffer(base, spare, used, d, best), L.pow2(d),
        max, cursor, retained, first, reserve, loaded, pike, below)

def state(+fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +i: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar) ->
    {qa(U32.is_lt(Snap.count(snap), Live.CacheCap(fix)), fix, snap, ix, i, dc, st, ar) == Real.state(fix, snap, ix, i, dc, st, ar) : R.Qa}:
  Loop.Fixed{_, _, _, _, _, _, _, _} = fix
  Cache.Snapshot{_, _, _} = snap
  {==}

def step(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +c: U32, +p: U32, +i: U32, +w: U32, +dc: R.Dc, +s: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +spin: Bool,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +d: Nat, +lim: Nat,
    +dep: N.lt(Live.Depth(fix), 32n), +cap: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    max: N.le(U32.to_nat(Live.CacheCap(fix)), U32.to_nat(R.seed.id())),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs), old, 0)), ss: A.Shape(R.Th, d, spare),
    eqlim: {lim == L.pow2(31n) : Nat}, fit: N.lt(Cold.fuel(Live.Engine(fix)), lim),
    +off: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    offCache: {Pick.test(c, row, Live.CacheCap(fix), dc) == False{} : Bool},
    head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, String.get(s, 0n)),
    +read: Input.Read(Loop.source(fix), (i + w : U32), dc),
    cursor: Induct.Cursor(f, Loop.source(fix), s, (p + 1 : U32), (i + w : U32), dc),
    first: State.FirstRoom(Warm.start(fix), L.pow2(d)), reserve: Capacity.Reserves(hist, Live.Engine(fix), L.pow2(d)),
    vm: {R.ar.vm(Warm.existing(fix, old, spare, used, d, R.Vm{xs, best})) ==
      (Warm.existing(fix, old, spare, used, d, R.Vm{xs, best}), Resume.mapped(fix, R.Vm{xs, best})) : R.Ar & R.Vm},
    pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix)), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, Snap.table(snap), ix, Snap.count(snap), row, i, R.Dc{c, w},
      Warm.existing(fix, old, spare, used, d, R.Vm{xs, best}), spin)) == Loop.model(fix, SCon{Chr{c}, s}, p, R.Vm{xs, best}) : Input.Answer()}:
  +st = {R.Vm{xs, best} : R.Vm}
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +out = Intern.next(st, Live.Engine(fix), c, q, dc, Live.Init(fix), Warm.start(fix))
  +use = U32.is_lt(Snap.count(snap), Live.CacheCap(fix))
  -ar = Warm.existing(fix, old, spare, used, d, st)
  -got = Real.state(fix, snap, ix, j, dc, out, ar)
  -known = qa(use, fix, snap, ix, j, dc, out, ar)
  -want = Loop.model(fix, s, q, out)
  +live = Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs), old, 0)
  Real.step(f, fix, snap, ix, row, c, i, w, dc, p, s, st, st, spin, ar, Real.scalar(fix, s, c, dc, p, st, st, head, seed, {==}),
    read, offCache, off, vm,
    Equal.trans(Input.Answer(), Loop.iterate(f, fix, got), Loop.iterate(f, fix, known), want,
      Equal.cong(R.Qa, Input.Answer(), x => Loop.iterate(f, fix, x), got, known,
        Equal.sym(R.Qa, known, got, state(fix, snap, ix, j, dc, out, ar))),
      resumed(use, f, fix, snap, hist, ix, s, q, j, dc, out, live, spare, used, Cap.best(Cap.Utf8Offsets{Loop.whole(fix)}, best), d,
        max, cursor, first, reserve,
        Real.certified(fix, snap, hist, ix, c, j, dc, q, xs, best, old, spare, used, d, lim, dep, cap, ready, hd, os, ss, eqlim, fit, off), pike, below)))
