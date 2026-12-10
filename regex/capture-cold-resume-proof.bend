import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-cold-proof.bend as Frame
import ./capture-live-same-proof.bend as Live
import ./capture-proof.bend as Cap
import ./capture-round-frame-proof.bend as Rebuild
import ../lemmas/array.bend as T
import ./byte-pike-idle-proof.bend as Packed
import ./capture-array-proof.bend as Ar
import ./capture-cold-offset-proof.bend as Offset
import ./capture-live-warm-proof.bend as Warm
import ./capture-qa-dispatch-proof.bend as Dispatch
import ./dfa-column-proof.bend as Col
import ./pike-skip-proof.bend as Pike
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./capture-loop-cold-flag-proof.bend as Flag
import ./capture-identity-proof.bend as Identity
import ./capture-same-proof.bend as Same
import bend-mathlib@0.8.0.0/nat.bend as N

def rows(snap: Cache.Snapshot) -> T.Tree<R.Sk>:
  Cache.Snapshot{a, _, _} = snap
  a

def table(snap: Cache.Snapshot) -> T.Tree<R.Tr>:
  Cache.Snapshot{_, a, _} = snap
  a

def count(snap: Cache.Snapshot) -> U32:
  Cache.Snapshot{_, _, n} = snap
  n

def Below(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +row: U32, +c: U32,
    +j: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +prior: R.Vm, -a: Array<U32>, -old: R.Ar, +room: Nat) -> Type:
  Cache.Snapshot{+rows, +tab, +n} = snap
  +env = Live.Engine(fix)
  +whole = Loop.whole(fix)
  +cap = Live.CacheCap(fix)
  (@+ik:R.Ik -> @+b:T.Tree<R.Sk> -> @-q:R.Qst -> @+same:Bool ->
    Flag.If(same, R.ik.id(ik), row, st, prior) ->
    Round.Ready(Cache.Snapshot{b, Cache.replaced(tab, rows, env, row, c, R.ik.id(ik)), R.ik.n(ik)},
      Cache.Wrote{hist, Cache.Snapshot{rows, tab, n}, row, c, R.ik.id(ik)}, Live.Depth(fix), cap, R.ik.keys(ik), env) ->
    Cache.Target(b, R.ik.n(ik), env, T.read(R.Sk, rows, row), c, R.ik.id(ik)) ->
    Cold.Continue(U32.is_lt(R.ik.id(ik), cap), old, q, Cap.vm.state(Cap.Utf8Offsets{whole}, st), Cap.offsets(whole, Live.Init(fix)), room,
      Cache.Wrote{hist, Cache.Snapshot{rows, tab, n}, row, c, R.ik.id(ik)}, env) ->
    {Live.spin(f, fix, Rebuild.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, R.ik.id(ik))), q, same)) ==
      Loop.model(fix, s, p, st) : Input.Answer()})

def resume(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +row: U32, +c: U32, -r: R.Rq, -a: Array<U32>,
    +j: U32, +dc: R.Dc, -old: R.Ar, +room: Nat, +p: U32, +s: String, +st: R.Vm, +prior: R.Vm,
    assembled: Frame.Assembled(rows(snap), table(snap), count(snap), hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), row, c,
      r, a, j, dc, old, Cap.offsets(Loop.whole(fix), Live.Init(fix))),
    continuation: Cold.Continue(U32.is_lt(Entry.row(r), Live.CacheCap(fix)), old,
      Entry.status(R.qa.from(r, old, Cap.offsets(Loop.whole(fix), Live.Init(fix)), Live.CacheCap(fix))),
      Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), Cap.offsets(Loop.whole(fix), Live.Init(fix)), room,
      Cache.Wrote{hist, snap, row, c, Entry.row(r)}, Live.Engine(fix)),
    identity: (@+dst:U32 -> {Entry.row(r) == dst : U32} ->
      @-A:Type -> (@+same:Bool -> {Rebuild.flag(r) == same : Bool} -> Flag.If(same, dst, row, st, prior) -> A) -> A),
    below: Below(f, fix, snap, hist, row, c, j, dc, p, s, st, prior, a, old, room)) ->
    {Live.spin(f, fix, R.qa.from(r, old, Cap.offsets(Loop.whole(fix), Live.Init(fix)), Live.CacheCap(fix))) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (+ik, (+b, (+rowEq, (eq, (ready, target))))) = assembled
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +whole = Input.source.whole(src)
  +bi = Cap.offsets(whole, init)
  +mapped = Cap.vm.state(Cap.Utf8Offsets{whole}, st)
  +frame = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  -got = R.qa.from(r, old, bi, cap)
  -q = Entry.status(got)
  -flag = Rebuild.flag(r)
  -rebuilt = Rebuild.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, Entry.row(r))), q, flag)
  %Equal.sym(R.Qa, got, rebuilt, eq) : {Live.spin(f, k, _) == Loop.model(k, s, p, st) : Input.Answer()}
  %Equal.sym(U32, Entry.row(r), R.ik.id(ik), rowEq) :
    {Live.spin(f, k, Rebuild.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, _)), q, flag)) ==
    Loop.model(k, s, p, st) : Input.Answer()}
  identity(R.ik.id(ik), rowEq,
    {Live.spin(f, k, Rebuild.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, R.ik.id(ik))), q, flag)) ==
      Loop.model(k, s, p, st) : Input.Answer()},
    +same => flagEq => certified =>
      %Equal.sym(Bool, flag, same, flagEq) :
        {Live.spin(f, k, Rebuild.rebuild((a, (ik, (j, dc))), T.reify(R.Tr, Cache.replaced(tab, rows, env, row, c, R.ik.id(ik))), q, _)) ==
          Loop.model(k, s, p, st) : Input.Answer()};
      below(ik, b, q, same, certified,
        (%rowEq : Round.Ready(Cache.Snapshot{b, Cache.replaced(tab, rows, env, row, c, _), R.ik.n(ik)}, Cache.Wrote{hist, frame, row, c, _},
          depth, cap, R.ik.keys(ik), env); ready),
        target,
        (%rowEq : Cold.Continue(U32.is_lt(_, cap), old, q, mapped, bi, room, Cache.Wrote{hist, frame, row, c, _}, env); continuation)))

def advance(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +j: U32, +c: U32,
    +dc: R.Dc, -ar: R.Ar, +st: R.Vm, dec: Input.Read(Loop.source(fix), j, dc),
    on: {Dispatch.test(c, row, Live.CacheCap(fix), dc) == True{} : Bool},
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.TrNo{}) : Array<R.Tr> & R.Tr},
    vm: {R.ar.vm(ar) == (ar, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)) : R.Ar & R.Vm}) ->
    {Live.advance(fix, tab, ix, n, row, j, ar, c) ==
      R.qa.from(Cold.learner(Live.Engine(fix), Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st),
        T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, n, Live.CacheCap(fix), Col.offset(row, c), j, dc, c,
        Cap.offsets(Loop.whole(fix), Live.Init(fix)), Warm.start(fix)), ar, Cap.offsets(Loop.whole(fix), Live.Init(fix)), Live.CacheCap(fix)) : R.Qa}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +d} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, d} : Loop.Fixed}
  +whole = Input.source.whole(src)
  +mapped = Cap.vm.state(Cap.Utf8Offsets{whole}, st)
  +bi = Cap.offsets(whole, init)
  +idx = Col.offset(row, c)
  -a = T.reify(U32, Packed.tree(whole))
  -t = T.reify(R.Tr, tab)
  -want = R.qa.from(Cold.learner(env, mapped, a, t, ix, n, cap, idx, j, dc, c, bi, start), ar, bi, cap)
  Equal.trans(R.Qa, Live.advance(k, tab, ix, n, row, j, ar, c), Live.cached.state(k, tab, ix, n, row, j, c, dc, ar), want,
    Live.cached(k, tab, ix, n, row, j, c, dc, ar, dec, on),
    Dispatch.miss(env, a, j, t, ix, n, row, ar, mapped, c, dc, bi, start, cap, rd, vm))

def identity(+env: Cache.Machine, +whole: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, +row: U32, +c: U32,
    +j: U32, +dc: R.Dc, +p: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    rowEq: {(Col.offset(row, c) / 128 : U32) == row : U32}, +dst: U32,
    dstEq: {Entry.row(Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), a, tab, ix, n, cap, Col.offset(row, c), j, dc,
      c, Cap.offsets(whole, init), start)) == dst : U32}, -A: Type,
    use: (@+same:Bool -> {Rebuild.flag(Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), a, tab, ix, n, cap,
      Col.offset(row, c), j, dc, c, Cap.offsets(whole, init), start)) == same : Bool} ->
      Flag.If(same, dst, row, Warm.next(env, R.Vm{xs, best}, c, p, init, start, dc), R.Vm{xs, best}) -> A)) -> A:
  +st = {R.Vm{xs, best} : R.Vm}
  +lr = Round.real.learn(env, st, c)
  +idx = Col.offset(row, c)
  -rq = Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, st), a, tab, ix, n, cap, idx, j, dc, c, Cap.offsets(whole, init), start)
  +same = Identity.flag(lr, row, dst, xs)
  exact : {Rebuild.flag(rq) == same : Bool} =
    (%dstEq : {Rebuild.flag(rq) == Identity.flag(lr, row, _, xs) : Bool};
      %rowEq : {Rebuild.flag(rq) == Identity.flag(lr, _, Entry.row(rq), xs) : Bool};
      Flag.projected(env, whole, xs, best, a, tab, ix, n, cap, idx, j, dc, c, init, start))
  use(same, exact, Flag.checked(same, env, row, dst, xs, best, c, p, dc, init, start, last, lastEq, fit, {==}))

def step(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32,
    +i: U32, +w: U32, +dc: R.Dc, +p: U32, +s: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +ref: R.Vm, +flag: Bool, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +used: U32, +d: Nat,
    +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    rowEq: {(Col.offset(row, c) / 128 : U32) == row : U32},
    scalar: {Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref) ==
      Pike.ref(s, Loop.runner(fix), (p + 1 : U32), Warm.next(Live.Engine(fix), R.Vm{xs, best}, c, (p + 1 : U32), Live.Init(fix), Warm.start(fix), dc)) : Warm.LiveAnswer()},
    dec: Input.Read(Loop.source(fix), (i + w : U32), dc), on: {Dispatch.test(c, row, Live.CacheCap(fix), dc) == True{} : Bool},
    rd: {Array.get(R.Tr, T.reify(R.Tr, table(snap)), Col.offset(row, c)) == (T.reify(R.Tr, table(snap)), R.TrNo{}) : Array<R.Tr> & R.Tr},
    vm: {R.ar.vm(Warm.existing(fix, base, spare, used, d, R.Vm{xs, best})) ==
      (Warm.existing(fix, base, spare, used, d, R.Vm{xs, best}), Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, R.Vm{xs, best})) : R.Ar & R.Vm},
    facts: Offset.runtime(rows(snap), table(snap), count(snap), hist, Live.Depth(fix), Live.CacheCap(fix), Live.Engine(fix), ix, row, c,
      T.reify(U32, Packed.tree(Loop.whole(fix))), (i + w : U32), dc, Loop.whole(fix), xs, best, Live.Init(fix), Warm.start(fix),
      (p + 1 : U32), Ar.filled(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs), base, 0), spare, used, d, Cap.best(Cap.Utf8Offsets{Loop.whole(fix)}, best)),
    below: Below(f, fix, snap, hist, row, c, (i + w : U32), dc, (p + 1 : U32), s,
      Warm.next(Live.Engine(fix), R.Vm{xs, best}, c, (p + 1 : U32), Live.Init(fix), Warm.start(fix), dc),
      R.Vm{xs, best}, T.reify(U32, Packed.tree(Loop.whole(fix))), Warm.existing(fix, base, spare, used, d, R.Vm{xs, best}), L.pow2(d))) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, table(snap), ix, count(snap), row, i, R.Dc{c, w},
      Warm.existing(fix, base, spare, used, d, R.Vm{xs, best}), flag)) == Loop.model(fix, SCon{Chr{c}, s}, p, ref) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (frame, continuation) = facts
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +whole = Input.source.whole(src)
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +st = {R.Vm{xs, best} : R.Vm}
  +out = Warm.next(env, st, c, q, init, start, dc)
  +bi = Cap.offsets(whole, init)
  -a = T.reify(U32, Packed.tree(whole))
  -ar = Warm.existing(k, base, spare, used, d, st)
  -r = Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, st), a, T.reify(R.Tr, tab), ix, n, cap, Col.offset(row, c), j, dc, c, bi, start)
  -from = Loop.iterate(1n+f, k, Live.live(k, tab, ix, n, row, i, R.Dc{c, w}, ar, flag))
  -next = Live.advance(k, tab, ix, n, row, j, ar, c)
  -via = Live.spin(f, k, R.qa.from(r, ar, bi, cap))
  -goal = Loop.model(k, SCon{Chr{c}, s}, p, ref)
  Equal.trans(Input.Answer(), from, Live.spin(f, k, next), goal, Live.drive(f, k, tab, ix, n, row, i, c, w, ar, flag),
    Equal.trans(Input.Answer(), Live.spin(f, k, next), via, goal,
      Equal.cong(R.Qa, Input.Answer(), state => Live.spin(f, k, state), next, R.qa.from(r, ar, bi, cap),
        advance(k, tab, ix, n, row, j, c, dc, ar, st, dec, on, rd, vm)),
      (%Equal.sym(Warm.LiveAnswer(), Pike.ref(SCon{Chr{c}, s}, Loop.runner(k), p, ref), Pike.ref(s, Loop.runner(k), q, out), scalar) :
        {via == Input.output(whole, _) : Input.Answer()};
        resume(f, k, Cache.Snapshot{rows, tab, n}, hist, row, c, r, a, j, dc, ar, L.pow2(d), q, s, out, st, frame, continuation,
          identity(env, whole, xs, best, a, T.reify(R.Tr, tab), ix, n, cap, row, c, j, dc, q, init, start, last, lastEq, fit, rowEq), below))))
