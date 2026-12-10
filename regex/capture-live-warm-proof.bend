import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-idle-proof.bend as Packed
import ./capture-array-proof.bend as Ar
import ./capture-buffer-proof.bend as Buffer
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-idle-step-proof.bend as Loop
import ./capture-learn-proof.bend as Learn
import ./capture-live-same-proof.bend as Live
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Dispatch
import ./capture-round-answer-proof.bend as Answer
import ./capture-same-proof.bend as Same
import ./capture-spin-refine-proof.bend as Refine
import ./capture-replay-offset-proof.bend as Offset
import ./pike-skip-proof.bend as Pike
import ./capture-warm-state-proof.bend as Warm
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ./dfa-first-proof.bend as First
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next(env: Cache.Machine, +st: R.Vm, +c: U32, +p: U32, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +dc: R.Dc) -> R.Vm:
  Learn.replay.lr(Round.real.learn(env, st, c), st, init, p, start, R.Dc.char(dc))

def loaded.move(+st: R.Vm, +want: R.Vm, -ar: R.Ar, -q: R.Qst, +min: Nat, mapped: {st == want : R.Vm},
    from: Entry.loaded(st, ar, q, min)) -> Entry.loaded(want, ar, q, min):
  %mapped : Entry.loaded(_, ar, q, min)
  from

def status.move(-q: R.Qst, -q0: R.Qst, -ar: R.Ar, +st: R.Vm, +min: Nat, same: {q == q0 : R.Qst},
    loaded: Entry.loaded(st, ar, q, min)) -> Entry.loaded(st, ar, q0, min):
  %same : Entry.loaded(st, ar, _, min)
  loaded

def Outcome(+rows: T.Tree<R.Sk>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32, -got: R.Qa, -a: Array<U32>, -t: Array<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +mapped: R.Vm, +room: Nat) -> Type:
  (&dst: U32 -> &ar: R.Ar ->
    {got == R.Qa{a, t, ix, n, dst, j, dc, R.qa.status(ar), False{}} : R.Qa} &
    Cache.Target(rows, n, env, T.read(R.Sk, rows, row), c, dst) & Entry.loaded(mapped, ar, R.qa.status(ar), room))

def Threads(st: R.Vm) -> List<&2, R.Th>:
  R.Vm{xs, _} = st
  xs

def Best(st: R.Vm) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  R.Vm{_, best} = st
  best

def transfer(+whole: String, env: Cache.Machine, +row: U32, +c: U32, -got: R.Qa, -a: Array<U32>, -t: Array<R.Tr>,
    +rows: T.Tree<R.Sk>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +j: U32, +p: U32, +dc: R.Dc, +st: R.Vm,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +d: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, pos: {j == Cap.offset(whole, p) : U32},
    facts: Warm.After(rows, n, env, row, c, got, a, t, ix, j, dc, base, spare, Cap.threads(Cap.Utf8Offsets{whole}, Threads(st)),
      Cap.best(Cap.Utf8Offsets{whole}, Best(st)), d, Cap.offsets(whole, init), start)) ->
    Outcome(rows, n, env, row, c, got, a, t, ix, j, dc, Cap.vm.state(Cap.Utf8Offsets{whole}, next(env, st, c, p, init, start, dc)), L.pow2(d)):
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  R.Vm{+xs, +best} = st
  (+dst, (+frame, (target, loaded))) = facts
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +ms = Cap.threads(pr, xs)
  +mb = Cap.best(pr, best)
  +byte = {R.Vm{ms, mb} : R.Vm}
  +lr = R.learn(byte, c, prog, fuel, slots, any)
  +cap = U32.shln(1, d)
  +bi = Cap.offsets(whole, init)
  +peek = R.Dc.char(dc)
  ar = Buffer.cached.result(lr, Ar.filled(ms, base, 0), spare, ms, cap, mb, bi, j, start, peek)
  -output = Hit.output(lr, a, t, ix, n, j, dc, dst, base, spare, ms, mb, cap, bi, start)
  +qeq = Equal.trans(R.Qst, Entry.status(got), Entry.status(output), R.qa.status(ar),
    Equal.cong(R.Qa, R.Qst, Entry.status, got, output, frame),
    Warm.output.status(lr, a, t, ix, n, j, dc, dst, base, spare, ms, mb, cap, bi, start))
  +scalar = {R.Vm{xs, best} : R.Vm}
  +mapped = Cap.vm.state(pr, next(Cache.Machine{prog, fuel, slots, any}, scalar, c, p, init, start, dc))
  +after = Learn.replay.lr(lr, byte, bi, j, start, peek)
  (dst, (ar, (frame, (target, loaded.move(after, mapped, ar, R.qa.status(ar), L.pow2(d),
    Offset.round(whole, scalar, slots, prog, fuel, c, any, init, p, j, start, peek, pos),
    status.move(Entry.status(got), R.qa.status(ar), ar, after, L.pow2(d), qeq, loaded))))))

def qa(+fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +dst: U32, +j: U32, +dc: R.Dc, ar: R.Ar) -> R.Qa:
  R.Qa{T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, n, dst, j, dc, R.qa.status(ar), False{}}

def Below(+f: Nat, +fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +row: U32, +c: U32, +j: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +room: Nat) -> Type:
  (@+dst:U32 -> @-ar:R.Ar ->
    Cache.Target(rows, n, Live.Engine(fix), T.read(R.Sk, rows, row), c, dst) ->
    Entry.loaded(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), ar, R.qa.status(ar), room) ->
    {Loop.iterate(f, fix, qa(fix, tab, ix, n, dst, j, dc, ar)) == Loop.model(fix, s, p, st) : Input.Answer()})

def continue(+f: Nat, fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +row: U32, +c: U32, +j: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +room: Nat, -got: R.Qa,
    facts: Outcome(rows, n, Live.Engine(fix), row, c, got, T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab),
      ix, j, dc, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), room),
    below: Below(f, fix, rows, tab, ix, n, row, c, j, dc, p, s, st, room)) ->
    {Live.spin(f, fix, got) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +d} = fix
  (+dst, (ar, (frame, (target, loaded)))) = facts
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, d} : Loop.Fixed}
  %Equal.sym(R.Qa, got, qa(k, tab, ix, n, dst, j, dc, ar), frame) :
    {Live.spin(f, k, _) == Loop.model(k, s, p, st) : Input.Answer()}
  below(dst, ar, target, loaded)

def LiveAnswer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def step(+f: Nat, +fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +row: U32, +c: U32, +i: U32, +w: U32, +dc: R.Dc, +p: U32, +s: String, +st: R.Vm, +ref: R.Vm, +room: Nat, -ar: R.Ar, +flag: Bool,
    scalar: {Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref) == Pike.ref(s, Loop.runner(fix), (p + 1 : U32), st) : LiveAnswer()},
    facts: Outcome(rows, n, Live.Engine(fix), row, c, Live.advance(fix, tab, ix, n, row, (i + w : U32), ar, c),
      T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, (i + w : U32), dc, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), room),
    below: Below(f, fix, rows, tab, ix, n, row, c, (i + w : U32), dc, (p + 1 : U32), s, st, room)) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) == Loop.model(fix, SCon{Chr{c}, s}, p, ref) : Input.Answer()}:
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  +r = Loop.runner(fix)
  -call = Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag))
  -next = Live.advance(fix, tab, ix, n, row, j, ar, c)
  -mid = Live.spin(f, fix, next)
  -want = Loop.model(fix, SCon{Chr{c}, s}, p, ref)
  Equal.trans(Input.Answer(), call, mid, want, Live.drive(f, fix, tab, ix, n, row, i, c, w, ar, flag),
    (%Equal.sym(LiveAnswer(), Pike.ref(SCon{Chr{c}, s}, r, p, ref), Pike.ref(s, r, q, st), scalar) :
      {mid == Input.output(Loop.whole(fix), _) : Input.Answer()};
      continue(f, fix, rows, tab, ix, n, row, c, j, dc, q, s, st, room, next, facts, below)))

def moved(+rows: T.Tree<R.Sk>, +n: U32, +env: Cache.Machine, +row: U32, +c: U32, -got: R.Qa, -want: R.Qa, -a: Array<U32>, -t: Array<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +mapped: R.Vm, +room: Nat, eq: {got == want : R.Qa},
    facts: Outcome(rows, n, env, row, c, want, a, t, ix, j, dc, mapped, room)) ->
    Outcome(rows, n, env, row, c, got, a, t, ix, j, dc, mapped, room):
  %Equal.sym(R.Qa, got, want, eq) : Outcome(rows, n, env, row, c, _, a, t, ix, j, dc, mapped, room)
  facts

def existing(+fix: Loop.Fixed, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +n: U32, +d: Nat, +st: R.Vm) -> R.Ar:
  Buffer.loaded(base, spare, n, U32.shln(1, d), Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st))

def start(fix: Loop.Fixed) -> Maybe<&2, List<&2, R.Inst>>:
  Loop.Fixed{_, _, _, start, _, _, _, _} = fix
  start

def program(fix: Loop.Fixed) -> R.Trie<R.Inst>:
  Loop.Fixed{_, Cache.Machine{prog, _, _, _}, _, _, _, _, _, _} = fix
  prog

def physical(fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32,
    +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, +j: U32, +dc: R.Dc, +p: U32, +st: R.Vm,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +d: Nat, size: {U32.to_nat(count) == Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, Threads(st))) : Nat},
    hd: N.lt(d, 32n), os: A.Shape(R.Th, d, base), ss: A.Shape(R.Th, d, spare),
    room: N.le(Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, Threads(st))), L.pow2(d)), code: Hit.Code(Live.Engine(fix)),
    named: {R.vm.key(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)) == T.read(R.Sk, rows, row) : R.Sk},
    pos: {j == Cap.offset(Loop.whole(fix), p) : U32}, dec: Input.Read(Loop.source(fix), j, dc), on: {Dispatch.test(c, row, Live.CacheCap(fix), dc) == True{} : Bool},
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.Tr{actual, hit, ops, fresh}) : Array<R.Tr> & R.Tr},
    known: Cache.Entry(R.Tr{actual, hit, ops, fresh}, rows, n, Live.Engine(fix), row, c),
    reserve: Capacity.Fits(R.Tr{actual, hit, ops, fresh}, L.pow2(d))) ->
    Outcome(rows, n, Live.Engine(fix), row, c, Live.advance(fix, tab, ix, n, row, j, existing(fix, base, spare, count, d, st), c),
      T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, j, dc,
      Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, next(Live.Engine(fix), st, c, p, Live.Init(fix), start(fix), dc)), L.pow2(d)):
  Loop.Fixed{+src, +env, +init, +initial, +lead, +asc, +cap, +depth} = fix
  R.Vm{+xs, +best} = st
  +scalar = {R.Vm{xs, best} : R.Vm}
  +k = {Loop.Fixed{src, env, init, initial, lead, asc, cap, depth} : Loop.Fixed}
  +whole = Input.source.whole(src)
  +pr = {Cap.Utf8Offsets{whole} : Cap.Projection}
  +bi = Cap.offsets(whole, init)
  +ms = Cap.threads(pr, xs)
  +mb = Cap.best(pr, best)
  -a = T.reify(U32, Packed.tree(whole))
  -t = T.reify(R.Tr, tab)
  -ar = existing(k, base, spare, count, d, scalar)
  -got = Live.advance(k, tab, ix, n, row, j, ar, c)
  -warm = Live.cached.state(k, tab, ix, n, row, j, c, dc, ar)
  +out = Cap.vm.state(pr, next(env, scalar, c, p, init, initial, dc))
  moved(rows, n, env, row, c, got, warm, a, t, ix, j, dc, out, L.pow2(d),
    Live.cached(k, tab, ix, n, row, j, c, dc, ar, dec, on),
    transfer(whole, env, row, c, warm, a, t, rows, ix, n, j, p, dc, scalar, base, spare, d, init, initial, pos,
      Warm.normal(rows, tab, n, env, row, c, actual, hit, ops, fresh, a, ix, j, dc, base, spare, ms, mb, count, d, cap, bi, initial,
        size, hd, os, ss, room, code, named, rd, known, reserve)))

def scalar(fix: Loop.Fixed, +tail: String, +c: U32, +d: U32, +w: U32, +p: U32, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ref: R.Vm, +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), cover: First.RootCover(start(fix), program(fix), Some{Chr{d}}),
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, Some{Chr{d}}),
    scan: {Pike.observed(R.Vm{xs, best}, Loop.runner(fix), Some{Chr{c}}) == Pike.observed(ref, Loop.runner(fix), Some{Chr{c}}) : R.Sc}) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, ref) ==
      Pike.ref(SCon{Chr{d}, tail}, Loop.runner(fix), (p + 1 : U32), next(Live.Engine(fix), R.Vm{xs, best}, c, (p + 1 : U32), Live.Init(fix), start(fix), R.Dc{d, w})) : LiveAnswer()}:
  Loop.Fixed{_, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +initial, +lead, +asc, _, _} = fix
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +r = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, initial, lead, asc} : Pike.Runner}
  +s = {SCon{Chr{d}, tail} : String}
  +q = (p + 1 : U32)
  +st = {R.Vm{xs, best} : R.Vm}
  Equal.sym(LiveAnswer(), Pike.ref(s, r, q, next(e, st, c, q, init, initial, R.Dc{d, w})), Pike.ref(SCon{Chr{c}, s}, r, p, ref),
    Answer.interior(tail, xs, best, ref, slots, last, lastEq, prog, fuel, c, d, p, any, init, initial, fit, code, tags, cover, seed, scan))

# Ordinary warm replay keeps the cache and packed input, and resumes from
# the chosen row with the scalar captures mapped at the next byte offset.
def round(+f: Nat, fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +c: U32,
    +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, +i: U32, +w: U32, +d: U32, +dw: U32, +p: U32, +tail: String,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ref: R.Vm, +flag: Bool,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +depth: Nat,
    size: {U32.to_nat(count) == Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs)) : Nat}, hd: N.lt(depth, 32n),
    os: A.Shape(R.Th, depth, base), ss: A.Shape(R.Th, depth, spare), room: N.le(Same.count(Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, xs)), L.pow2(depth)),
    +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    +code: Refine.Code(Live.Engine(fix)), tags: Refine.Tags(Live.Engine(fix)), cover: First.RootCover(start(fix), program(fix), Some{Chr{d}}),
    seed: Pike.SeedOK(Loop.runner(fix), (p + 1 : U32), Some{Chr{c}}, Some{Chr{d}}),
    scan: {Pike.observed(R.Vm{xs, best}, Loop.runner(fix), Some{Chr{c}}) == Pike.observed(ref, Loop.runner(fix), Some{Chr{c}}) : R.Sc},
    named: {R.vm.key(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, R.Vm{xs, best})) == T.read(R.Sk, rows, row) : R.Sk},
    pos: {(i + w : U32) == Cap.offset(Loop.whole(fix), (p + 1 : U32)) : U32}, dec: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    on: {Dispatch.test(c, row, Live.CacheCap(fix), R.Dc{d, dw}) == True{} : Bool},
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.Tr{actual, hit, ops, fresh}) : Array<R.Tr> & R.Tr},
    known: Cache.Entry(R.Tr{actual, hit, ops, fresh}, rows, n, Live.Engine(fix), row, c), reserve: Capacity.Fits(R.Tr{actual, hit, ops, fresh}, L.pow2(depth)),
    below: Below(f, fix, rows, tab, ix, n, row, c, (i + w : U32), R.Dc{d, dw}, (p + 1 : U32), SCon{Chr{d}, tail},
      next(Live.Engine(fix), R.Vm{xs, best}, c, (p + 1 : U32), Live.Init(fix), start(fix), R.Dc{d, dw}), L.pow2(depth))) ->
    {Loop.iterate(1n+f, fix, Live.live(fix, tab, ix, n, row, i, R.Dc{c, w}, existing(fix, base, spare, count, depth, R.Vm{xs, best}), flag)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, ref) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +initial, +lead, +asc, +cap, +cd} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +k = {Loop.Fixed{src, env, init, initial, lead, asc, cap, cd} : Loop.Fixed}
  +st = {R.Vm{xs, best} : R.Vm}
  +dc = {R.Dc{d, dw} : R.Dc}
  +out = next(env, st, c, (p + 1 : U32), init, initial, dc)
  step(f, k, rows, tab, ix, n, row, c, i, w, dc, p, SCon{Chr{d}, tail}, out, ref, L.pow2(depth), existing(k, base, spare, count, depth, st), flag,
    scalar(k, tail, c, d, dw, p, xs, best, ref, last, lastEq, fit, code, tags, cover, seed, scan),
    physical(k, rows, tab, ix, n, row, c, actual, hit, ops, fresh, (i + w : U32), dc, (p + 1 : U32), st, base, spare, count, depth,
      size, hd, os, ss, room, code, named, pos, dec, on, rd, known, reserve), below)
