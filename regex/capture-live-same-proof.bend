import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Packed
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-table-proof.bend as Cache
import ./capture-idle-step-proof.bend as Loop
import ./capture-proof.bend as Cap
import ./capture-qa-dispatch-proof.bend as Dispatch
import ./capture-round-answer-proof.bend as Answer
import ./capture-same-proof.bend as Same
import ./capture-spin-refine-proof.bend as Refine
import ./dfa-column-proof.bend as Col
import ./capture-spin-ready-proof.bend as Spin
import ./capture-spin-proof.bend as Cell
import ./pike-skip-proof.bend as Pike
import ../lemmas/array.bend as T
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../bytes/append-proof.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def live(+fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +i: U32, +dc: R.Dc, ar: R.Ar, +same: Bool) -> R.Qa:
  R.Qa{T.reify(U32, Packed.tree(Loop.whole(fix))), T.reify(R.Tr, tab), ix, n, row, i, dc, R.QLive{ar}, same}

def advance(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, +j: U32, ar: R.Ar, +c: U32) -> R.Qa:
  Loop.Fixed{+src, env, init, start, _, _, cap, _} = fix
  +whole = Input.source.whole(src)
  Dispatch.step(env, R.dec(T.reify(U32, Packed.tree(whole)), Input.source.len(src), j), j,
    T.reify(R.Tr, tab), ix, n, row, ar, c, Cap.offsets(whole, init), start, cap)

def spin(+fuel: Nat, fix: Loop.Fixed, next: R.Qa) -> Input.Answer():
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Loop.iterate(fuel, Loop.Fixed{src, env, init, start, lead, asc, cap, depth}, R.qa.spin(next, fuel, Input.source.len(src), cap))

def drive(+f: Nat, fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +i: U32, +c: U32, +w: U32, -ar: R.Ar, +flag: Bool) ->
    {Loop.iterate(1n+f, fix, live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) ==
      spin(f, fix, advance(fix, tab, ix, n, row, (i + w : U32), ar, c)) : Input.Answer()}:
  Loop.Fixed{_, Cache.Machine{_, _, _, _}, _, _, _, _, _, _} = fix
  {==}

def CacheCap(fix: Loop.Fixed) -> U32:
  Loop.Fixed{_, _, _, _, _, _, cap, _} = fix
  cap

def Depth(fix: Loop.Fixed) -> Nat:
  Loop.Fixed{_, _, _, _, _, _, _, depth} = fix
  depth

def cached.state(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +j: U32, +c: U32, +dc: R.Dc, ar: R.Ar) -> R.Qa:
  Loop.Fixed{+src, env, init, start, _, _, cap, _} = fix
  +whole = Input.source.whole(src)
  Hit.use(env, Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)), T.reify(U32, Packed.tree(whole)),
    ix, n, row, c, j, dc, ar, Cap.offsets(whole, init), start, cap)

def cached(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +j: U32, +c: U32, +dc: R.Dc, -ar: R.Ar, next: Input.Read(Loop.source(fix), j, dc),
    on: {Dispatch.test(c, row, CacheCap(fix), dc) == True{} : Bool}) ->
    {advance(fix, tab, ix, n, row, j, ar, c) == cached.state(fix, tab, ix, n, row, j, c, dc, ar) : R.Qa}:
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  -a = T.reify(U32, Packed.tree(whole))
  -t = T.reify(R.Tr, tab)
  +bi = Cap.offsets(whole, init)
  %Equal.sym(Array<U32> & R.Dc, R.dec(a, len, j), (a, dc), next) :
    {Dispatch.step(env, _, j, t, ix, n, row, ar, c, bi, start, cap) == cached.state(k, tab, ix, n, row, j, c, dc, ar) : R.Qa}
  Dispatch.cached(env, a, j, t, ix, n, row, ar, c, dc, bi, start, cap, on)

def physical(fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +j: U32, +c: U32, +dc: R.Dc, -ar: R.Ar, next: Input.Read(Loop.source(fix), j, dc),
    on: {Dispatch.test(c, row, CacheCap(fix), dc) == True{} : Bool},
    identity: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.TrSame{}) : Array<R.Tr> & R.Tr},
    id: {(Col.offset(row, c) / 128 : U32) == row : U32}, status: {R.qa.status(ar) == R.QLive{ar} : R.Qst}) ->
    {advance(fix, tab, ix, n, row, j, ar, c) == live(fix, tab, ix, n, row, j, dc, ar, True{}) : R.Qa}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +whole = Input.source.whole(src)
  -a = T.reify(U32, Packed.tree(whole))
  -t = T.reify(R.Tr, tab)
  +bi = Cap.offsets(whole, init)
  -otherwise = cached.state(k, tab, ix, n, row, j, c, dc, ar)
  -such : R.Qa = R.Qa{a, t, ix, n, row, j, dc, R.qa.status(ar), True{}}
  Equal.trans(R.Qa, advance(k, tab, ix, n, row, j, ar, c), otherwise, live(k, tab, ix, n, row, j, dc, ar, True{}),
    cached(k, tab, ix, n, row, j, c, dc, ar, next, on),
    Equal.trans(R.Qa, otherwise, such, live(k, tab, ix, n, row, j, dc, ar, True{}),
      Hit.same.read(env, tab, n, ix, row, c, a, j, dc, ar, cap, bi, start, identity, id),
      Equal.cong(R.Qst, R.Qa, q => R.Qa{a, t, ix, n, row, j, dc, q, True{}}, R.qa.status(ar), R.QLive{ar}, status)))


def Engine(fix: Loop.Fixed) -> Cache.Machine:
  Loop.Fixed{_, env, _, _, _, _, _, _} = fix
  env
def scalar(fix: Loop.Fixed, +tail: String, +p: U32, +c: U32, +d: U32, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +ref: R.Vm, +rows: T.Tree<R.Sk>, +n: U32, +row: U32, +last: U32, lastEq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk}, code: Refine.Code(Engine(fix)), tags: Refine.Tags(Engine(fix)),
    cell: Cache.Hot(R.TrSame{}, rows, n, Engine(fix), row, c), scan: {Pike.observed(R.Vm{xs, best}, Loop.runner(fix), Some{Chr{c}}) ==
      Pike.observed(ref, Loop.runner(fix), Some{Chr{c}}) : R.Sc}) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, tail}}, Loop.runner(fix), p, ref) ==
      Pike.ref(SCon{Chr{d}, tail}, Loop.runner(fix), (p + 1 : U32), R.Vm{xs, best}) : Answer.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  +env = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +r = {Pike.Runner{Pike.Engine{prog, fuel, init, any}, start, lead, asc} : Pike.Runner}
  +s = {SCon{Chr{d}, tail} : String}
  +j = (p + 1 : U32)
  +st = {R.Vm{xs, best} : R.Vm}
  +sc = Pike.observed(st, r, Some{Chr{c}})
  +e = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  Equal.trans(Answer.Answer(), Pike.ref(SCon{Chr{c}, s}, r, p, ref), Pike.ref(s, r, j, Pike.next.vm(None{}, sc, e, j, c, s)), Pike.ref(s, r, j, st),
    Pike.ref.next(s, c, e, start, lead, asc, p, ref, sc, scan),
    Equal.cong(R.Vm, Answer.Answer(), v => Pike.ref(s, r, j, v), Refine.step(env, st, c, d, j, init), st,
      Refine.cell(env, xs, best, rows, n, row, c, d, j, init, last, lastEq, fit, named, code, tags, cell)))

def spin.state(+fuel: Nat, fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +i: U32, +dc: R.Dc, ar: R.Ar) -> R.Qa:
  Loop.Fixed{+src, _, _, _, _, _, +cap, _} = fix
  R.qa.spin.if(True{}, T.reify(U32, Packed.tree(Input.source.whole(src))), T.reify(R.Tr, tab), ix, n, row, i, dc, R.QLive{ar}, fuel, Input.source.len(src), cap)

def Init(fix: Loop.Fixed) -> List<&2, Maybe<&2, U32>>:
  Loop.Fixed{_, _, init, _, _, _, _, _} = fix
  init

def Below(+fuel: Nat, +fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, -ar: R.Ar, +st: R.Vm) -> Type:
  (@+s:String -> @+p:U32 -> @+i:U32 -> @+dc:R.Dc -> N.le(1n+String.length(s), fuel) -> S.scalars(s) ->
    Input.At(Loop.whole(fix), s, p, i) -> Input.Read(Loop.source(fix), i, dc) -> Input.Aligned(Loop.source(fix), s, p, i, dc) ->
    {Loop.iterate(fuel, fix, live(fix, tab, ix, n, row, i, dc, ar, False{})) == Loop.model(fix, s, p, st) : Input.Answer()})

def resumed(+fuel: Nat, fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32, -ar: R.Ar,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, enough: N.le(1n+String.length(s), fuel), valid: S.scalars(s),
    below: Below(fuel, fix, tab, ix, n, row, ar, st),
    spun: Spin.After(fuel, Loop.source(fix), s, p, i, tab, ix, n, row, CacheCap(fix), R.QLive{ar}, spin.state(fuel, fix, tab, ix, n, row, i, dc, ar),
      Engine(fix), Init(fix), st)) ->
    {spin(fuel, fix, live(fix, tab, ix, n, row, i, dc, ar, True{})) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +close, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  (+walked, (_, (scalar, (+end, (place, (rd, (cursor, moved))))))) = spun
  +k = {Loop.Fixed{src, Cache.Machine{prog, close, slots, any}, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +tail = String.drop(s, walked)
  +q = Bytes.advance(walked, p)
  +j = Bytes.advance(walked, i)
  -hop = spin.state(fuel, k, tab, ix, n, row, i, dc, ar)
  -to = live(k, tab, ix, n, row, j, end, ar, False{})
  %Equal.sym(R.Qa, hop, to, moved) : {Loop.iterate(fuel, k, _) == Loop.model(k, s, p, st) : Input.Answer()}
  +r = Loop.runner(k)
  %Equal.sym(Answer.Answer(), Pike.ref(s, r, p, st), Pike.ref(tail, r, q, st), scalar) :
    {Loop.iterate(fuel, k, to) == Input.output(Loop.whole(k), _) : Input.Answer()}
  below(tail, q, j, end, N.le_trans(1n+String.length(tail), 1n+String.length(s), fuel, Input.drop.bound(walked, s), enough),
    Input.drop.scalars(walked, s, valid), place, rd, cursor)

def step(+fuel: Nat, +fix: Loop.Fixed, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    +i: U32, +w: U32, +c: U32, +dc: R.Dc, -ar: R.Ar, +flag: Bool, +s: String, +p: U32, +st: R.Vm, +ref: R.Vm,
    moved: {advance(fix, tab, ix, n, row, (i + w : U32), ar, c) == live(fix, tab, ix, n, row, (i + w : U32), dc, ar, True{}) : R.Qa},
    scalar: {Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref) == Pike.ref(s, Loop.runner(fix), (p + 1 : U32), st) : Answer.Answer()},
    enough: N.le(1n+String.length(s), fuel), valid: S.scalars(s), below: Below(fuel, fix, tab, ix, n, row, ar, st),
    spun: Spin.After(fuel, Loop.source(fix), s, (p + 1 : U32), (i + w : U32), tab, ix, n, row, CacheCap(fix), R.QLive{ar},
      spin.state(fuel, fix, tab, ix, n, row, (i + w : U32), dc, ar), Engine(fix), Init(fix), st)) ->
    {Loop.iterate(1n+fuel, fix, live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) == Loop.model(fix, SCon{Chr{c}, s}, p, ref) : Input.Answer()}:
  +j = (i + w : U32)
  +q = (p + 1 : U32)
  -call = Loop.iterate(1n+fuel, fix, live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag))
  -raw = advance(fix, tab, ix, n, row, j, ar, c)
  -after = live(fix, tab, ix, n, row, j, dc, ar, True{})
  -mid = spin(fuel, fix, raw)
  -want = Loop.model(fix, SCon{Chr{c}, s}, p, ref)
  Equal.trans(Input.Answer(), call, mid, want, drive(fuel, fix, tab, ix, n, row, i, c, w, ar, flag),
    (%Equal.sym(R.Qa, raw, after, moved) : {spin(fuel, fix, _) == want : Input.Answer()};
      %Equal.sym(Answer.Answer(), Pike.ref(SCon{Chr{c}, s}, Loop.runner(fix), p, ref), Pike.ref(s, Loop.runner(fix), q, st), scalar) :
        {spin(fuel, fix, after) == Input.output(Loop.whole(fix), _) : Input.Answer()};
      resumed(fuel, fix, tab, ix, n, row, ar, s, q, j, dc, st, enough, valid, below, spun)))

def eligible(+c: U32, +row: U32, +cap: U32, +d: U32, +w: U32,
    ascii: {U32.is_lt(c, 128) == True{} : Bool}, inside: {U32.is_lt(row, cap) == True{} : Bool}) ->
    {Dispatch.test(c, row, cap, R.Dc{d, w}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(c, 128), True{}, ascii) :
    {Bool.and(Bool.and(_, U32.is_lt(row, cap)), True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(row, cap), True{}, inside) : {Bool.and(Bool.and(True{}, _), True{}) == True{} : Bool}
  {==}

def affine.read(+tab: T.Tree<R.Tr>, +row: U32, +c: U32, same: {T.read(R.Tr, tab, Col.offset(row, c)) == R.TrSame{} : R.Tr}) ->
    {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.TrSame{}) : Array<R.Tr> & R.Tr}:
  +i = Col.offset(row, c)
  -t = T.reify(R.Tr, tab)
  %same : {Array.get(R.Tr, t, i) == (t, _) : Array<R.Tr> & R.Tr}
  Equal.sym(Array<R.Tr> & R.Tr, (t, T.read(R.Tr, tab, i)), Array.get(R.Tr, t, i), T.tree_get(R.Tr, tab, i))

# The warm identity branch changes only the cursor, first by its affine hit
# and then by the certified ASCII run. The capture arrays and row stay live.
def round(+fuel: Nat, fix: Loop.Fixed, +rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +row: U32, +hist: Cache.History, +i: U32, +w: U32, +c: U32, +d: U32, +dw: U32, -ar: R.Ar, +flag: Bool, +tail: String, +p: U32,
    +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ref: R.Vm, +last: U32,
    +lastEq: {last == R.seed.id() : U32}, +fit: N.le(Same.count(xs), U32.to_nat(last)),
    +named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk}, +code: Refine.Code(Engine(fix)), +tags: Refine.Tags(Engine(fix)),
    +dep: N.lt(Nat.add(Depth(fix), 7n), 32n), +capFit: N.le(U32.to_nat(CacheCap(fix)), L.pow2(Depth(fix))),
    +sound: Cache.Sound(hist, Cache.Snapshot{rows, tab, n}, Depth(fix), Engine(fix)), hit: Cell.CellHit(tab, row, CacheCap(fix), c),
    status: {R.qa.status(ar) == R.QLive{ar} : R.Qst},
    scan: {Pike.observed(R.Vm{xs, best}, Loop.runner(fix), Some{Chr{c}}) == Pike.observed(ref, Loop.runner(fix), Some{Chr{c}}) : R.Sc},
    enough: N.le(1n+String.length(SCon{Chr{d}, tail}), fuel), valid: S.scalars(SCon{Chr{d}, tail}),
    bounds: Input.Bound(Loop.source(fix)), at: Input.At(Loop.whole(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32)),
    +read: Input.Read(Loop.source(fix), (i + w : U32), R.Dc{d, dw}),
    cursor: Input.Aligned(Loop.source(fix), SCon{Chr{d}, tail}, (p + 1 : U32), (i + w : U32), R.Dc{d, dw}),
    below: Below(fuel, fix, tab, ix, n, row, ar, R.Vm{xs, best})) ->
    {Loop.iterate(1n+fuel, fix, live(fix, tab, ix, n, row, i, R.Dc{c, w}, ar, flag)) ==
      Loop.model(fix, SCon{Chr{c}, SCon{Chr{d}, tail}}, p, ref) : Input.Answer()}:
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  (+ascii, (+inside, +stored)) = hit
  +k = {Loop.Fixed{src, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +s = {SCon{Chr{d}, tail} : String}
  +dc = {R.Dc{d, dw} : R.Dc}
  +q = (p + 1 : U32)
  +j = (i + w : U32)
  +rowFit = N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(cap), L.pow2(depth), Word.lt.nat(row, cap, inside), capFit)
  step(fuel, k, tab, ix, n, row, i, w, c, dc, ar, flag, s, p, R.Vm{xs, best}, ref,
    physical(k, tab, ix, n, row, j, c, dc, ar, read, eligible(c, row, cap, d, dw, ascii, inside),
      affine.read(tab, row, c, stored), Hit.row(row, c, depth, dep, rowFit, Word.lt.nat(c, 128, ascii)), status),
    scalar(k, tail, p, c, d, xs, best, ref, rows, n, row, last, lastEq, fit, named, code, tags,
      Refine.known(rows, tab, n, hist, depth, cap, row, c, env, dep, capFit, sound, (ascii, (inside, stored))), scan),
    enough, valid, below,
    Spin.run(True{}, fuel, src, s, q, j, rows, tab, ix, n, row, cap, dc, R.QLive{ar}, env, init, xs, best,
      hist, depth, last, lastEq, fit, named, code, tags, dep, capFit, sound, bounds, at, read, {==}, cursor))
