import Base
import ./capture-dfa-monitor-proof.bend as Monitor
import ./dfa-idle-proof.bend as Rows
import ./capture-dfa-skip-proof.bend as Replay
import ./capture-dfa-saved-proof.bend as Caps
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-prior-proof.bend as Prior
import ./dfa-array-proof.bend as A
import ./dfa-byte-advance-proof.bend as Advance
import ./dfa-byte-drive-proof.bend as Drive
import ./dfa-byte-fuel-proof.bend as Fuel
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-kind-proof.bend as Kind
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-resume-proof.bend as Resume
import ./dfa-byte-search-proof.bend as Search
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-init-proof.bend as Init
import ./dfa-start-proof.bend as Start
import ./dfa-lead-proof.bend as Lead
import ./dfa-skip-proof.bend as LeadScan
import ../encoding/utf8-spec.bend as Utf8
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-step-proof.bend as Dfa
import ./utf8-aligned-proof.bend as Align
import bend-mathlib@0.8.0.0/bool.bend as B
import ./dfa-str-start-proof.bend as StrStart
import ./dfa-str-loop-proof.bend as Str
import ./dfa-table-certificate.bend as Cert
import ./dfa-loop-state-proof.bend as State
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rest(+src: Input.Source, +pos: Skip.Place) -> U32:
  (Input.source.len(src) - Skip.index(pos) : U32)

def env(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>) -> Byte.Env:
  Byte.Env{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead), R.dk.sk(lead, asc), R.dk.cap(rest(src, pos)), Input.source.len(src)}

def words(+src: Input.Source, +pos: Skip.Place) -> Search.Words:
  Search.Words{0, Search.primed.word(src, pos), 0}

def observed(full: Bool, more: Bool, skip: Bool, +src: Input.Source, +pos: Skip.Place, +cache: Str.Cache) ->
    Search.Observed(Bool.pick(R.Db, full, R.DbFull{}, Bool.pick(R.Db, more, Bool.pick(R.Db, skip, R.DbSkip{}, R.DbPrime{}), R.DbEnd{})),
      src, pos, Skip.kind(pos), Skip.index(pos), words(src, pos), cache):
  match full more skip:
    case True{} _ _:
      Unit{}
    case False{} False{} _:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case False{} True{} False{}:
      {==}

def phase(+src: Input.Source, +pos: Skip.Place, +lead: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> R.Db:
  R.dfa.mode(Skip.kind(pos), Skip.index(pos), Input.source.len(src), R.dk.sk(lead, asc), R.DbPrime{})

def rounds(+src: Input.Source, +pos: Skip.Place) -> Nat:
  Nat.add(Nat.mul(6n, U32.to_nat(rest(src, pos))), 16n)

def id(+from: U32, +wb: Bool, +pb: U32) -> U32:
  Bool.pick(U32, U32.is_eq(from, 0), 0, Kind.kind(wb, pb))

def setup(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +pb: U32) -> Array<U32> & R.Dr:
  R.dfab.init((Skip.buffer(src), pb), Input.source.len(src), Skip.index(pos), prog, fuel, wb, asc, lead)

def cache(+src: Input.Source, +pos: Skip.Place) -> Str.Cache:
  +len = rest(src, pos)
  +d = R.dk.depth(len)
  Str.Cache{Cert.EmptyTable{}, Init.initial(d), A.fill(U32, Nat.add(d, 7n), 0), R.dk.keys(R.dk.cap(len)), 3}

def cap.fit(+cap: U32, +d: Nat, eq: {U32.to_nat(cap) == L.pow2(d) : Nat}) -> N.le(U32.to_nat(cap), L.pow2(d)):
  %Equal.sym(Nat, U32.to_nat(cap), L.pow2(d), eq) : N.le(_, L.pow2(d))
  N.le_refl(L.pow2(d))

def depth.tab(+d: Nat, +dt: Nat, eq: {dt == Nat.add(d, 7n) : Nat}, fit: N.lt(dt, 32n)) -> N.lt(Nat.add(d, 7n), 32n):
  %eq : N.lt(_, 32n)
  fit

def fixed(+src: Input.Source, +e: Byte.Env, +d: Nat, +dt: Nat, +limit: Nat,
    bounds: Input.Bound(src), same.len: {Learn.length(e) == Input.source.len(src) : U32},
    +lim: {limit == L.pow2(32n) : Nat}, layout: Init.Layout(d, dt, Drive.capacity(e))) -> Search.Fixed(src, e, d, limit):
  (hd, (tab, (dtEq, (+capEq, (idle, _))))) = layout
  +td = depth.tab(d, dt, dtEq, tab)
  (bounds, (same.len, (lim, (hd, (td, (cap.fit(Drive.capacity(e), d, capEq),
    StrStart.room(d, Drive.capacity(e), limit, lim, capEq, td, idle)))))))

def seeded(+f: Nat, +mode: R.Db, a: Array<U32> & U32, tab: Array<U32>, sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +i: U32, +id: U32, +e: Byte.Env) -> Array<U32> & R.Dr:
  Byte.run(f, mode, R.Dzb0{}, a, (tab, 0), sts, keys, 3, Byte.Pos{i, id, i, 0}, e)

def bridge(+f: Nat, +sk: Bool, +len: U32, +i: U32, +j: U32, +k: U32, +t: T.Tree<U32>, +d: Nat, +dt: Nat, +cap: U32, +e: Byte.Env,
    id.eq: {j == k : U32}, depth.eq: {dt == Nat.add(d, 7n) : Nat},
    rows: {T.reify(R.Sk, Init.initial(d)) == R.dk.sts(d) : Array<R.Sk>},
    table: {T.reify(U32, A.fill(U32, Nat.add(d, 7n), 0)) == Array.new(U32, Nat.add(d, 7n), 0) : Array<U32>}) ->
    {seeded(f, R.dfa.mode(j, i, len, sk, R.DbPrime{}), Array.get(U32, T.reify(U32, t), (i >> 2n : U32)),
      Array.new(U32, dt, 0), R.dk.sts(d), R.dk.keys(cap), i, j, e) ==
     seeded(f, R.dfa.mode(k, i, len, sk, R.DbPrime{}), (T.reify(U32, t), T.read(U32, t, (i >> 2n : U32))),
      T.reify(U32, A.fill(U32, Nat.add(d, 7n), 0)), T.reify(R.Sk, Init.initial(d)), R.dk.keys(cap), i, k, e) : Array<U32> & R.Dr}:
  +x = (i >> 2n : U32)
  +keys = R.dk.keys(cap)
  -actual : Array<U32> & U32 = Array.get(U32, T.reify(U32, t), x)
  -sealed : Array<U32> & U32 = (T.reify(U32, t), T.read(U32, t, x))
  -sts = R.dk.sts(d)
  -rsts = T.reify(R.Sk, Init.initial(d))
  -rt = T.reify(U32, A.fill(U32, Nat.add(d, 7n), 0))
  -m = R.dfa.mode(k, i, len, sk, R.DbPrime{})
  -target = seeded(f, m, sealed, rt, rsts, keys, i, k, e)
  -first = seeded(f, R.dfa.mode(j, i, len, sk, R.DbPrime{}), actual, Array.new(U32, dt, 0), sts, keys, i, j, e)
  -second = seeded(f, m, actual, Array.new(U32, dt, 0), sts, keys, i, k, e)
  -third = seeded(f, m, sealed, Array.new(U32, dt, 0), sts, keys, i, k, e)
  -fourth = seeded(f, m, sealed, Array.new(U32, Nat.add(d, 7n), 0), sts, keys, i, k, e)
  -fifth = seeded(f, m, sealed, Array.new(U32, Nat.add(d, 7n), 0), rsts, keys, i, k, e)
  -Out = Array<U32> & R.Dr
  e1 = Equal.cong(U32, Out, z => seeded(f, R.dfa.mode(z, i, len, sk, R.DbPrime{}), actual, Array.new(U32, dt, 0), sts, keys, i, z, e), j, k, id.eq)
  e2 = Equal.cong(Array<U32> & U32, Out, a => seeded(f, m, a, Array.new(U32, dt, 0), sts, keys, i, k, e), actual, sealed,
    Equal.sym(Array<U32> & U32, sealed, actual, T.tree_get(U32, t, x)))
  e3 = Equal.cong(Nat, Out, dep => seeded(f, m, sealed, Array.new(U32, dep, 0), sts, keys, i, k, e), dt, Nat.add(d, 7n), depth.eq)
  e4 = Equal.cong(Array<R.Sk>, Out, rs => seeded(f, m, sealed, Array.new(U32, Nat.add(d, 7n), 0), rs, keys, i, k, e),
    sts, rsts, Equal.sym(Array<R.Sk>, rsts, sts, rows))
  e5 = Equal.cong(Array<U32>, Out, ts => seeded(f, m, sealed, ts, rsts, keys, i, k, e),
    Array.new(U32, Nat.add(d, 7n), 0), rt, Equal.sym(Array<U32>, rt, Array.new(U32, Nat.add(d, 7n), 0), table))
  Equal.trans(Out, first, second, target, e1, Equal.trans(Out, second, third, target, e2,
    Equal.trans(Out, third, fourth, target, e3, Equal.trans(Out, fourth, fifth, target, e4, e5))))

def drive(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +pb: U32,
    kind: {id(Skip.index(pos), wb, pb) == Skip.kind(pos) : U32},
    dtEq: {R.dk.tab(rest(src, pos)) == Nat.add(R.dk.depth(rest(src, pos)), 7n) : Nat},
    rows: {T.reify(R.Sk, Init.initial(R.dk.depth(rest(src, pos)))) == R.dk.sts(R.dk.depth(rest(src, pos))) : Array<R.Sk>},
    tab: {T.reify(U32, A.fill(U32, Nat.add(R.dk.depth(rest(src, pos)), 7n), 0)) == Array.new(U32, Nat.add(R.dk.depth(rest(src, pos)), 7n), 0) : Array<U32>}) ->
    {setup(src, pos, prog, fuel, wb, asc, lead, pb) == Drive.run(rounds(src, pos), src,
      Search.wordsAt(phase(src, pos, lead, asc), pos, Skip.kind(pos), Skip.index(pos), words(src, pos)), cache(src, pos), env(src, pos, prog, fuel, wb, asc, lead)) : Array<U32> & R.Dr}:
  +i = Skip.index(pos)
  +l = rest(src, pos)
  bridge(rounds(src, pos), R.dk.sk(lead, asc), Input.source.len(src), i, id(i, wb, pb), Skip.kind(pos),
    Idle.tree(Input.source.whole(src)), R.dk.depth(l), R.dk.tab(l), R.dk.cap(l), env(src, pos, prog, fuel, wb, asc, lead), kind, dtEq, rows, tab)

# Abstract the packed call here so rewriting its result does not normalize
# the concrete fuel and initial arrays (bendlang/bend#1071).
def output.cast(+src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +want: Bool, -got: Array<U32> & R.Dr, -next: Array<U32> & R.Dr,
    eq: {got == next : Array<U32> & R.Dr}, result: Search.Output(src, e, mon, want, next)) -> Search.Output(src, e, mon, want, got):
  %Equal.sym(Array<U32> & R.Dr, got, next, eq) : Search.Output(src, e, mon, want, _)
  result

def cache.ready(+d: Nat, +cap: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    evidence: Start.Established(d, cap, prog, fuel, wb)) ->
    State.Ready(Cert.EmptyTable{}, Init.initial(d), A.fill(U32, Nat.add(d, 7n), 0), d, 3, cap, R.dk.keys(cap), prog, fuel, wb):
  (_, (_, state)) = evidence
  state

def Starting(+src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +mon: Monitor.Watch<Shift.scan.env(e)>) -> Type:
  @+row:R.Sk -> {row == R.dk.key(Skip.kind(pos), Nil{}) : R.Sk} -> Monitor.DataAt(src, Shift.scan.env(e), mon, pos, row, Skip.index(pos))

def initial.use(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +pb: U32, +origin: Loop.Restart, +mon: Monitor.Watch<Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead))>,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    at: Loop.StartAt(origin, src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
    ok: Advance.PlaceOK(src, env(src, pos, prog, fuel, wb, asc, lead), pos),
    within: N.le(U32.to_nat(Skip.index(pos)), U32.to_nat(Input.source.len(src))),
    +small: N.lt(U32.to_nat(Skip.kind(pos)), 3n),
    kind: {id(Skip.index(pos), wb, pb) == Skip.kind(pos) : U32},
    layout: Init.Layout(R.dk.depth(rest(src, pos)), R.dk.tab(rest(src, pos)), R.dk.cap(rest(src, pos))),
    dtEq: {R.dk.tab(rest(src, pos)) == Nat.add(R.dk.depth(rest(src, pos)), 7n) : Nat},
    +state: Drive.CacheReady(R.dk.depth(rest(src, pos)), cache(src, pos), env(src, pos, prog, fuel, wb, asc, lead)),
    check: Starting(src, env(src, pos, prog, fuel, wb, asc, lead), pos, mon)) ->
    Search.Output(src, env(src, pos, prog, fuel, wb, asc, lead), mon, Skip.answer(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
      setup(src, pos, prog, fuel, wb, asc, lead, pb)):
  +l = rest(src, pos)
  +d = R.dk.depth(l)
  +c = cache(src, pos)
  +i = Skip.index(pos)
  +k = Skip.kind(pos)
  +sk = R.dk.sk(lead, asc)
  +e = env(src, pos, prog, fuel, wb, asc, lead)
  +m = phase(src, pos, lead, asc)
  +f = rounds(src, pos)
  +want = Skip.answer(Shift.scan.env(e), pos)
  -got = setup(src, pos, prog, fuel, wb, asc, lead, pb)
  -next = Drive.run(f, src, Search.wordsAt(m, pos, k, i, words(src, pos)), c, e)
  active = Advance.mode(src, pos, k, sk, R.DbPrime{}, sk, yes => yes, _ => {==}, yes => yes)
  obs = observed(U32.is_eq(k, R.seed.id()), U32.is_lt(i, Input.source.len(src)), sk && U32.is_le(k, 2), src, pos, c)
  saved : Loop.Saved(src, e, i, want) = (pos, (origin, (at, ({==}, {==}))))
  budget = Fuel.packed.start(Input.source.len(src), i, Fuel.overhead(m), within,
    N.le_trans(Fuel.overhead(m), 6n, 16n, Advance.limit(m), {==}))
  output.cast(src, e, mon, want, got, next, drive(src, pos, prog, fuel, wb, asc, lead, pb, kind, dtEq,
      Init.initial.array(d), A.fill.bridge(U32, Nat.add(d, 7n), 0)),
    Search.checked(f, src, e, mon, d, limit, fixed(src, e, d, R.dk.tab(l), limit, bounds, {==}, lim, layout))(
      m, pos, k, i, words(src, pos), c, want,
      ((state, (small, (ok, (active, (obs, (saved, (Search.idle.trace.eq(e, pos, c, d, small, state), budget))))))),
        check(T.read(R.Sk, Drive.cache.rows(c), k), Rows.read(k, Drive.cache.rows(c),
          Str.cache.rows(Cert.EmptyTable{}, Init.initial(d), A.fill(U32, Nat.add(d, 7n), 0), d, 3, R.dk.cap(l), R.dk.keys(R.dk.cap(l)), prog, fuel, wb, state), small)))))

def prior.id(zero: Bool, +i: U32, +wb: Bool, +b: U32, +c: U32, eq: {U32.is_eq(i, 0) == zero : Bool},
    same: Dfa.context(Prior.prev.char(zero, b), Some{Chr{c}})) -> {id(i, wb, b) == R.dk.of(wb, c) : U32}:
  match zero:
    case True{}:
      (bad, _) = same
      Empty.absurd({id(i, wb, b) == R.dk.of(wb, c) : U32}, B.true_ne_false()(bad))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(i, 0), False{}, eq) : {Bool.pick(U32, _, 0, Kind.kind(wb, b)) == R.dk.of(wb, c) : U32}
      Kind.checked(False{}, wb, b, c, same)

def after.id(src: Input.Source, +s: String, +q: U32, +i: U32, +wb: Bool, +c: U32,
    bounds: Input.Bound(src), at: Idle.Position(Input.source.whole(src), s, q, i, c)) ->
    {id(i, wb, Prior.prev.raw(Idle.tree(Input.source.whole(src)), i)) == R.dk.of(wb, c) : U32}:
  Input.Source{+whole, _, +limit} = src
  (fit, (bytes, _)) = bounds
  (+pre, (split, (_, enc))) = at
  +j = Align.byte.pos(Idle.prefix(pre, c))
  +t = Idle.tree(whole)
  %Equal.sym(U32, i, j, enc) : {id(_, wb, Prior.prev.raw(t, _)) == R.dk.of(wb, c) : U32}
  prior.id(U32.is_eq(j, 0), j, wb, Prior.prev.raw(t, j), c, {==}, Prior.context.encoded(pre, c, s, whole, limit, fit, bytes, split))

def idle.small(word: Bool) -> N.lt(U32.to_nat(Bool.pick(U32, word, 2, 1)), 3n):
  match word:
    case True{}:
      {==}
    case False{}:
      {==}

def origin.id(origin: Loop.Restart, +src: Input.Source, +pos: Skip.Place, +e: Skip.Engine,
    bounds: Input.Bound(src), at: Loop.StartAt(origin, src, e, pos)) ->
    N.lt(U32.to_nat(Skip.kind(pos)), 3n) &
    {id(Skip.index(pos), Skip.word.boundaries(e), Prior.prev.raw(Idle.tree(Input.source.whole(src)), Skip.index(pos))) == Skip.kind(pos) : U32}:
  match origin:
    case Loop.Begin{}:
      %Equal.sym(Skip.Place, pos, Skip.Place{Input.source.whole(src), 0, 0, 0}, at) :
        N.lt(U32.to_nat(Skip.kind(_)), 3n) &
        {id(Skip.index(_), Skip.word.boundaries(e), Prior.prev.raw(Idle.tree(Input.source.whole(src)), Skip.index(_))) == Skip.kind(_) : U32}
      ({==}, {==})
    case Loop.After{+c}:
      Skip.Place{+s, +q, +i, +k} = pos
      (prior, eq) = at
      +wb = Skip.word.boundaries(e)
      %Equal.sym(U32, k, R.dk.of(wb, c), eq) :
        N.lt(U32.to_nat(_), 3n) & {id(i, wb, Prior.prev.raw(Idle.tree(Input.source.whole(src)), i)) == _ : U32}
      (idle.small(wb && R.is_word(c)), after.id(src, s, q, i, wb, c, bounds, prior))

def start.within(src: Input.Source, pos: Skip.Place, e: Byte.Env, bounds: Input.Bound(src), ok: Advance.PlaceOK(src, e, pos)) ->
    N.le(U32.to_nat(Skip.index(pos)), U32.to_nat(Input.source.len(src))):
  Input.Source{+whole, +len, +limit} = src
  Skip.Place{+s, +q, +i, _} = pos
  (fit, (bytes, (_, (sz, _)))) = bounds
  (at, _) = ok
  Input.within(whole, s, len, q, i, limit, fit, bytes, sz, at)

def tab.eq(+d: Nat, +dt: Nat, +cap: U32, layout: Init.Layout(d, dt, cap)) -> {dt == Nat.add(d, 7n) : Nat}:
  (_, (_, (eq, _))) = layout
  eq

def run(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>) -> Array<U32> & R.Dr:
  +i = Skip.index(pos)
  R.dfab.init(Bytes.peek(Skip.buffer(src), (i - 1 : U32)), Input.source.len(src), i, prog, fuel, wb, asc, lead)

def peek.bridge(+t: T.Tree<U32>, +len: U32, +i: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>) ->
    {R.dfab.init(Bytes.peek(T.reify(U32, t), (i - 1 : U32)), len, i, prog, fuel, wb, asc, lead) ==
      R.dfab.init((T.reify(U32, t), Prior.prev.raw(t, i)), len, i, prog, fuel, wb, asc, lead) : Array<U32> & R.Dr}:
  Equal.cong(Array<U32> & U32, Array<U32> & R.Dr, pair => R.dfab.init(pair, len, i, prog, fuel, wb, asc, lead),
    Bytes.peek(T.reify(U32, t), (i - 1 : U32)), (T.reify(U32, t), Prior.prev.raw(t, i)), Hub.peek(t, (i - 1 : U32)))

def initial.peek(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +origin: Loop.Restart, +mon: Monitor.Watch<Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead))>,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    +at: Loop.StartAt(origin, src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
    +ok: Advance.PlaceOK(src, env(src, pos, prog, fuel, wb, asc, lead), pos),
    ready: N.lt(U32.to_nat(Skip.kind(pos)), 3n) &
      {id(Skip.index(pos), wb, Prior.prev.raw(Idle.tree(Input.source.whole(src)), Skip.index(pos))) == Skip.kind(pos) : U32},
    check: Starting(src, env(src, pos, prog, fuel, wb, asc, lead), pos, mon)) ->
    Search.Output(src, env(src, pos, prog, fuel, wb, asc, lead), mon, Skip.answer(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
      run(src, pos, prog, fuel, wb, asc, lead)):
  (small, kind) = ready
  +t = Idle.tree(Input.source.whole(src))
  +i = Skip.index(pos)
  +e = env(src, pos, prog, fuel, wb, asc, lead)
  +eng = Shift.scan.env(e)
  +want = Skip.answer(eng, pos)
  +len = rest(src, pos)
  +layout = Init.layout(len)
  +pb = Prior.prev.raw(t, i)
  output.cast(src, e, mon, want, run(src, pos, prog, fuel, wb, asc, lead), setup(src, pos, prog, fuel, wb, asc, lead, pb),
    peek.bridge(t, Input.source.len(src), i, prog, fuel, wb, asc, lead),
    initial.use(src, pos, prog, fuel, wb, asc, lead, pb, origin, mon, limit, lim, bounds, at, ok,
      start.within(src, pos, e, bounds, ok), small, kind, layout, tab.eq(R.dk.depth(len), R.dk.tab(len), R.dk.cap(len), layout),
      cache.ready(R.dk.depth(len), R.dk.cap(len), prog, fuel, wb, Start.start(len, prog, fuel, wb, layout)), check))

# The shipped byte DFA starts at a real scalar boundary and records it as its
# first replay point. The predecessor-byte read is affine and keeps the buffer.
def initial.checked(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +origin: Loop.Restart, +mon: Monitor.Watch<Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead))>,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    +at: Loop.StartAt(origin, src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
    ok: Advance.PlaceOK(src, env(src, pos, prog, fuel, wb, asc, lead), pos),
    check: Starting(src, env(src, pos, prog, fuel, wb, asc, lead), pos, mon)) ->
    Search.Output(src, env(src, pos, prog, fuel, wb, asc, lead), mon, Skip.answer(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
      run(src, pos, prog, fuel, wb, asc, lead)):
  initial.peek(src, pos, prog, fuel, wb, asc, lead, origin, mon, limit, lim, bounds, at, ok,
    origin.id(origin, src, pos, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), bounds, at), check)

def initial(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +origin: Loop.Restart,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    at: Loop.StartAt(origin, src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
    ok: Advance.PlaceOK(src, env(src, pos, prog, fuel, wb, asc, lead), pos)) ->
    Loop.Output(src, env(src, pos, prog, fuel, wb, asc, lead), Skip.answer(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
      run(src, pos, prog, fuel, wb, asc, lead)):
  +e = env(src, pos, prog, fuel, wb, asc, lead)
  Search.unwatch(src, e, Skip.answer(Shift.scan.env(e), pos), run(src, pos, prog, fuel, wb, asc, lead),
    initial.checked(src, pos, prog, fuel, wb, asc, lead, origin, Monitor.BoolOnly{}, limit, lim, bounds, at, ok, row => key => (Unit{}, Unit{})))

def compiled.guard(lead: Maybe<&2, List<&2, R.Inst>>, asc: Maybe<&2, R.Asc>, +s: String, +k: U32, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +wb: Bool, safe: LeadScan.SafeLead(lead, asc, s, k, prog, fuel, wb)) ->
    Advance.Guarded(R.dk.sk(lead, asc), s, k, Skip.Engine{prog, fuel, wb, R.asc.or(asc), R.lead.sets(lead)}):
  match lead asc:
    case Some{_} Some{_}:
      safe
    case Some{_} None{}:
      Unit{}
    case None{} Some{_}:
      Unit{}
    case None{} None{}:
      Unit{}

def Compiled(r: Maybe<&2, R.Regex>, +src: Input.Source, +pos: Skip.Place, +wb: Bool, +origin: Loop.Restart) -> Type:
  match r:
    case None{}:
      Unit
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, _, _, _, _, _, _}}:
      +e = env(src, pos, prog, fuel, wb, asc, lead)
      +eng = Shift.scan.env(e)
      Loop.StartAt(origin, src, eng, pos) -> Loop.Output(src, e, Skip.answer(eng, pos), run(src, pos, prog, fuel, wb, asc, lead))

def compiled.use(r: Maybe<&2, R.Regex>, +src: Input.Source, +s: String, +q: U32, +i: U32, +k: U32, +wb: Bool, +origin: Loop.Restart,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), s, q, i), valid: Utf8.scalars(s), safe: Lead.Compiled(r, s, k, wb)) ->
    Compiled(r, src, Skip.Place{s, q, i, k}, wb, origin):
  match r:
    case None{}:
      Unit{}
    case Some{R.Regex{+prog, +fuel, _, _, +lead, _, +asc, _, _, _, _, _, _}}:
      prior => initial(src, Skip.Place{s, q, i, k}, prog, fuel, wb, asc, lead, origin, limit, lim, bounds, prior,
        (at, (valid, compiled.guard(lead, asc, s, k, prog, fuel, wb, safe))))

# Successful compilation supplies all lead-scan evidence, including for a
# nullable pattern where the compiler disables the scan.
def compiled(+pat: String, +src: Input.Source, +s: String, +q: U32, +i: U32, +k: U32, +wb: Bool, +origin: Loop.Restart,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), s, q, i), valid: Utf8.scalars(s)) ->
    Compiled(R.compile(pat), src, Skip.Place{s, q, i, k}, wb, origin):
  compiled.use(R.compile(pat), src, s, q, i, k, wb, origin, limit, lim, bounds, at, valid, Lead.compile(pat, s, k, wb))

def capture.verdict(+src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +origin: Loop.Restart, +init: List<&2, Maybe<&2, U32>>,
    +tags: Replay.Tags(Shift.scan.env(e)), -run: Array<U32> & R.Dr,
    proof: Search.Output(src, e, Monitor.initial.watch(Shift.scan.env(e), pos, origin, init, tags), Skip.answer(Shift.scan.env(e), pos), run)) ->
    Caps.Output(src, Shift.scan.env(e), init, Replay.fresh(Shift.scan.env(e), pos, Caps.previous(origin), init), run):
  (got, (eq, (_, caps))) = proof
  (got, (eq, caps))

# From zero or a real nonzero byte boundary, the actual DFA's final restart
# preserves the full ordered Pike answer, including all capture slots.
def initial.captures(+src: Input.Source, +pos: Skip.Place, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool,
    +asc: Maybe<&2, R.Asc>, +lead: Maybe<&2, List<&2, R.Inst>>, +origin: Loop.Restart, +init: List<&2, Maybe<&2, U32>>,
    +limit: Nat, lim: {limit == L.pow2(32n) : Nat}, +bounds: Input.Bound(src),
    +tags: Replay.Tags(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead))),
    +at: Loop.StartAt(origin, src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos),
    ok: Advance.PlaceOK(src, env(src, pos, prog, fuel, wb, asc, lead), pos)) ->
    Caps.Output(src, Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), init,
      Replay.fresh(Shift.scan.env(env(src, pos, prog, fuel, wb, asc, lead)), pos, Caps.previous(origin), init), run(src, pos, prog, fuel, wb, asc, lead)):
  +e = env(src, pos, prog, fuel, wb, asc, lead)
  +eng = Shift.scan.env(e)
  capture.verdict(src, e, pos, origin, init, tags, run(src, pos, prog, fuel, wb, asc, lead),
    initial.checked(src, pos, prog, fuel, wb, asc, lead, origin, Monitor.initial.watch(eng, pos, origin, init, tags), limit, lim, bounds, at, ok,
      row => key => Monitor.initial.data(src, eng, pos, origin, row, init, tags, at, key)))
