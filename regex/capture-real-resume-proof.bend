import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-array-proof.bend as Ar
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-resume-proof.bend as Cold
import ./capture-cold-round-proof.bend as Bound
import ./capture-frontier-proof.bend as Frontier
import ./capture-idle-step-proof.bend as Loop
import ./capture-intern-proof.bend as Intern
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Dispatch
import ./capture-real-offset-proof.bend as Real
import ./pike-skip-proof.bend as Pike
import ./capture-round-answer-proof.bend as Answer
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def advance(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +j: U32, +c: U32,
    +dc: R.Dc, -ar: R.Ar, +st: R.Vm, +p: U32, dec: Input.Read(Loop.source(fix), j, dc),
    off: {Dispatch.test(c, row, Live.CacheCap(fix), dc) == False{} : Bool}, at: {j == Cap.offset(Loop.whole(fix), p) : U32},
    vm: {R.ar.vm(ar) == (ar, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)) : R.Ar & R.Vm}) ->
    {Live.advance(fix, tab, ix, n, row, j, ar, c) ==
      R.qa.from(R.rq.real(U32.is_lt(n, Live.CacheCap(fix)), T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, n, j, dc,
        Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, Intern.next(st, Live.Engine(fix), c, p, dc, Live.Init(fix), Warm.start(fix))), Live.CacheCap(fix)),
        ar, Cap.offsets(Loop.whole(fix), Live.Init(fix)), Live.CacheCap(fix)) : R.Qa}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +d} = fix
  Input.Source{+whole, +len, +limit} = src
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, init, start, lead, asc, cap, d} : Loop.Fixed}
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +mapped = Cap.vm.state(pr, st)
  +bi = Cap.offsets(whole, init)
  +out = Cap.vm.state(pr, Intern.next(st, env, c, p, dc, init, start))
  -a = T.reify(U32, Packed.tree(whole))
  -t = T.reify(R.Tr, tab)
  -real = Intern.packed(env, mapped, ar, a, t, ix, n, cap, j, dc, c, bi, start)
  -want = R.qa.from(R.rq.real(U32.is_lt(n, cap), a, t, ix, n, j, dc, out, cap), ar, bi, cap)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, dc), dec) :
    {Dispatch.step(env, _, j, t, ix, n, row, ar, c, bi, start, cap) == want : R.Qa}
  Equal.trans(R.Qa, Dispatch.step(env, (a, dc), j, t, ix, n, row, ar, c, bi, start, cap), real, want,
    Dispatch.plain(env, a, j, t, ix, n, row, ar, mapped, c, dc, bi, start, cap, off, vm),
    Real.advance(whole, env, st, c, p, j, dc, init, start, ar, a, t, ix, n, cap, at))

def no.spin.ik(ik: R.Ik, -a: Array<U32>, -t: Array<R.Tr>, +j: U32, +dc: R.Dc, +st: R.Vm,
    -ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32, +f: Nat, +len: U32) ->
    {R.qa.spin(R.qa.from(R.rq.ik(ik, a, t, j, dc, st), ar, init, cap), f, len, cap) ==
      R.qa.from(R.rq.ik(ik, a, t, j, dc, st), ar, init, cap) : R.Qa}:
  R.Ik{_, _, _} = ik
  {==}

def no.spin(room: Bool, -a: Array<U32>, -t: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +j: U32, +dc: R.Dc, +st: R.Vm,
    -ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +cap: U32, +f: Nat, +len: U32) ->
    {R.qa.spin(R.qa.from(R.rq.real(room, a, t, ix, n, j, dc, st, cap), ar, init, cap), f, len, cap) ==
      R.qa.from(R.rq.real(room, a, t, ix, n, j, dc, st, cap), ar, init, cap) : R.Qa}:
  match room:
    case False{}:
      {==}
    case True{}:
      no.spin.ik(R.intern(ix, n, cap, R.vm.key(st)), a, t, j, dc, st, ar, init, cap, f, len)

def state(fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +st: R.Vm, ar: R.Ar) -> R.Qa:
  Loop.Fixed{src, _, init, _, _, _, +cap, _} = fix
  Cache.Snapshot{_, tab, +n} = snap
  +whole = Input.source.whole(src)
  R.qa.from(R.rq.real(U32.is_lt(n, cap), T.reify(U32, Packed.tree(whole)), T.reify(R.Tr, tab), ix, n, j, dc,
    Cap.vm.state(Cap.Utf8Offsets{whole}, st), cap), ar, Cap.offsets(whole, init), cap)

def driven(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar) ->
    {Live.spin(f, fix, state(fix, snap, ix, j, dc, st, ar)) == Loop.iterate(f, fix, state(fix, snap, ix, j, dc, st, ar)) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +whole = Input.source.whole(src)
  +len = Input.source.len(src)
  -got = state(k, Cache.Snapshot{rows, tab, n}, ix, j, dc, st, ar)
  Equal.cong(R.Qa, Input.Answer(), qa => Loop.iterate(f, k, qa), R.qa.spin(got, f, len, cap), got,
    no.spin(U32.is_lt(n, cap), T.reify(U32, Packed.tree(whole)), T.reify(R.Tr, tab), ix, n, j, dc,
      Cap.vm.state(Cap.Utf8Offsets{whole}, st), ar, Cap.offsets(whole, init), cap, f, len))

def step(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32,
    +i: U32, +w: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +ref: R.Vm, +flag: Bool, -ar: R.Ar,
    scalar: {Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref) ==
      Pike.ref(s, Loop.runner(fix), (p + 1 : U32), Intern.next(st, Live.Engine(fix), c, (p + 1 : U32), dc, Live.Init(fix), Warm.start(fix))) : Warm.LiveAnswer()},
    dec: Input.Read(Loop.source(fix), (i + w : U32), dc),
    off: {Dispatch.test(c, row, Live.CacheCap(fix), dc) == False{} : Bool}, at: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32},
    vm: {R.ar.vm(ar) == (ar, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)) : R.Ar & R.Vm},
    below: {Loop.iterate(f, fix, state(fix, snap, ix, (i + w : U32), dc,
      Intern.next(st, Live.Engine(fix), c, (p + 1 : U32), dc, Live.Init(fix), Warm.start(fix)), ar)) ==
        Loop.model(fix, s, (p + 1 : U32), Intern.next(st, Live.Engine(fix), c, (p + 1 : U32), dc, Live.Init(fix), Warm.start(fix))) : Input.Answer()}) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, Cold.table(snap), ix, Cold.count(snap), row, i, R.Dc{c, w}, ar, flag)) ==
      Loop.model(fix, SCon{Chr{c}, s}, p, ref) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +cache = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +whole = Input.source.whole(src)
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +out = Intern.next(st, env, c, q, dc, init, start)
  -from = Loop.iterate(1n+f, k, Live.live(k, tab, ix, n, row, i, R.Dc{c, w}, ar, flag))
  -next = Live.advance(k, tab, ix, n, row, j, ar, c)
  -known = state(k, cache, ix, j, dc, out, ar)
  -goal = Loop.model(k, SCon{Chr{c}, s}, p, ref)
  -via = Loop.iterate(f, k, known)
  Equal.trans(Input.Answer(), from, Live.spin(f, k, next), goal, Live.drive(f, k, tab, ix, n, row, i, c, w, ar, flag),
    Equal.trans(Input.Answer(), Live.spin(f, k, next), via, goal,
      Equal.trans(Input.Answer(), Live.spin(f, k, next), Live.spin(f, k, known), via,
        Equal.cong(R.Qa, Input.Answer(), qa => Live.spin(f, k, qa), next, known,
          advance(k, tab, ix, n, row, j, c, dc, ar, st, q, dec, off, at, vm)),
        driven(f, k, cache, ix, j, dc, out, ar)),
      (%Equal.sym(Warm.LiveAnswer(), Pike.ref(SCon{Chr{c}, s}, Loop.runner(k), p, ref), Pike.ref(s, Loop.runner(k), q, out), scalar) :
        {via == Input.output(whole, _) : Input.Answer()};
        below)))

def scalar(fix: Loop.Fixed, +s: String, +c: U32, +dc: R.Dc, +p: U32, +st: R.Vm, +ref: R.Vm,
    head: {R.Dc.char(dc) == String.get(s, 0n) : Maybe<&2, Char>},
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, String.get(s, 0n)),
    scan: {Pike.observed(st, Loop.runner(fix), Some{Chr{c}}) == Pike.observed(ref, Loop.runner(fix), Some{Chr{c}}) : R.Sc}) ->
    {Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref) ==
      Pike.ref(s, Loop.runner(fix), (p + 1 : U32), Intern.next(st, Live.Engine(fix), c, (p + 1 : U32), dc, Live.Init(fix), Warm.start(fix))) : Warm.LiveAnswer()}:
  Loop.Fixed{_, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, _, _} = fix
  +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  +r = {Pike.Runner{e, start, lead, asc} : Pike.Runner}
  +j = (p + 1 : U32)
  +nc = String.get(s, 0n)
  +sc = Pike.observed(st, r, Some{Chr{c}})
  +out = R.run.step(st, prog, fuel, init, start, any, j, Chr{c}, nc)
  +model = Pike.next.vm(None{}, sc, e, j, c, s)
  +want = Pike.ref(s, r, j, model)
  +got = Pike.ref(SCon{Chr{c}, s}, r, p, ref)
  %Equal.sym(Maybe<&2, Char>, R.Dc.char(dc), nc, head) :
    {got == Pike.ref(s, r, j, R.run.step(st, prog, fuel, init, start, any, j, Chr{c}, _)) : Warm.LiveAnswer()}
  Equal.trans(Warm.LiveAnswer(), got, want, Pike.ref(s, r, j, out),
    Pike.ref.next(s, c, e, start, lead, asc, p, ref, sc, scan),
    Equal.sym(Warm.LiveAnswer(), Pike.ref(s, r, j, out), want, Answer.congruent(s, r, j, out, model,
      Input.step.observe(st, prog, fuel, init, start, any, j, c, nc, seed))))

def certified(fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +c: U32,
    +j: U32, +dc: R.Dc, +p: U32, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +d: Nat, +lim: Nat,
    dep: N.lt(Live.Depth(fix), 32n), capFit: N.le(U32.to_nat(Live.CacheCap(fix)), L.pow2(Live.Depth(fix))),
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs), old, 0)), ss: A.Shape(R.Th, d, spare),
    eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(Bound.fuel(Live.Engine(fix)), lim), at: {j == Cap.offset(Loop.whole(fix), p) : U32}) ->
    Real.After(U32.is_lt(Cold.count(snap), Live.CacheCap(fix)), snap, hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ix,
      T.reify(U32, Packed.tree(Loop.whole(fix))), j, dc,
      Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, Intern.next(R.Vm{xs, best}, Live.Engine(fix), c, p, dc, Live.Init(fix), Warm.start(fix))),
      Cap.offsets(Loop.whole(fix), Live.Init(fix)), Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs), old, 0), spare, used,
      Cap.best(Cap.Utf8Offsets{Loop.whole(fix)}, best), d):
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, _, _, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +whole = Input.source.whole(src)
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +st = {R.Vm{xs, best} : R.Vm}
  +mapped = Cap.vm.state(pr, st)
  +bi = Cap.offsets(whole, init)
  +peek = R.Dc.char(dc)
  +got = Intern.next(mapped, env, c, j, dc, bi, start)
  +out = Cap.vm.state(pr, Intern.next(st, env, c, p, dc, init, start))
  +fit = N.lt_of_le_of_lt(Frontier.count(got), fuel, lim, Frontier.real(mapped, prog, fuel, bi, start, any, j, Chr{c}, peek), fuelFit)
  Real.certified(U32.is_lt(n, cap), Cache.Snapshot{rows, tab, n}, hist, depth, cap, env, ix, Packed.tree(whole), j, dc, out, bi,
    Ar.filled(Cap.threads(pr, xs), old, 0), spare, used, Cap.best(pr, best), d, dep, capFit, ready, hd, os, ss, lim, eq,
    (%Real.next(whole, env, st, c, p, j, dc, init, start, at) : N.lt(Frontier.count(_), lim); fit))
