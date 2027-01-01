import Base
import ./capture-dfa-monitor-proof.bend as Monitor
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./dfa-byte-advance-proof.bend as Advance
import ./dfa-byte-drive-proof.bend as Drive
import ./dfa-byte-fuel-proof.bend as Fuel
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-column-proof.bend as Col
import ./dfa-byte-resume-proof.bend as Resume
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-cache-proof.bend as Cell
import ./dfa-table-certificate.bend as Cert
import ../encoding/utf8-arithmetic-proof.bend as Word
import ./dfa-learn-proof.bend as Key
import ./dfa-idle-proof.bend as Rows
import ./dfa-read-round-proof.bend as Terminal
import ./dfa-table-proof.bend as Table
import ./dfa-str-loop-proof.bend as Str
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

# The cursor relation is independent of the carried words; prime and read
# are the only rounds that rely on those words rather than re-reading.
type Words is Data:
  Words{byte: U32, next: U32, entry: U32}

def wordsAt(+mode: R.Db, pos: Skip.Place, +id: U32, +p: U32, words: Words) -> Drive.Round:
  Words{b, w, e} = words
  Drive.Round{mode, Byte.Pos{Skip.index(pos), id, p, b}, w, e}

def primed.word(+src: Input.Source, pos: Skip.Place) -> U32:
  T.read(U32, Idle.tree(Input.source.whole(src)), (Skip.index(pos) >> 2n : U32))

def Observed(mode: R.Db, +src: Input.Source, +pos: Skip.Place, +id: U32, +p: U32, +words: Words, +cache: Str.Cache) -> Data:
  match mode:
    case R.DbPrime{}:
      Words{_, w, _} = words
      {w == primed.word(src, pos) : U32}
    case R.DbRead{}:
      Words{+b, w, en} = words
      {wordsAt(R.DbRead{}, pos, id, p, Words{b, w, en}) == Drive.read(Idle.tree(Input.source.whole(src)), Drive.table(cache), Byte.Pos{Skip.index(pos), id, p, 0}) : Drive.Round}
    case _:
      Unit

def At(+s: String, +id: U32, cache: Str.Cache, e: Byte.Env) -> Bool:
  Byte.trace(s, T.read(R.Sk, Drive.cache.rows(cache), id), e)

def Physical(+f: Nat, +src: Input.Source, +e: Byte.Env, +d: Nat, +mode: R.Db, +pos: Skip.Place, +id: U32, +p: U32,
    +words: Words, +cache: Str.Cache, +want: Bool) -> Data:
  +Sigma<Drive.CacheReady(d, cache, e), _ => +Sigma<N.lt(U32.to_nat(id), U32.to_nat(Drive.cache.count(cache))), _ =>
    +Sigma<Advance.PlaceOK(src, e, pos), _ => +Sigma<Advance.Active(mode, src, pos, id, Advance.enabled(e)), _ =>
    +Sigma<Observed(mode, src, pos, id, p, words, cache), _ => +Sigma<Loop.Saved(src, e, p, want), _ =>
    +Sigma<{At(Resume.text(pos), id, cache, e) == want : Bool}, _ =>
      N.le(Fuel.cost(Resume.remaining(src, pos), Fuel.overhead(mode)), f)>>>>>>>

def Good(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db, +pos: Skip.Place, +id: U32, +p: U32,
    +words: Words, +cache: Str.Cache, +want: Bool) -> Data:
  +Sigma<Physical(f, src, e, d, mode, pos, id, p, words, cache, want), _ =>
    Monitor.DataAt(src, Shift.scan.env(e), mon, pos, T.read(R.Sk, Drive.cache.rows(cache), id), p)>

def Output(+src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +want: Bool, -r: Array<U32> & R.Dr) -> Type:
  &got:R.Dr -> {r == (Skip.buffer(src), got) : Array<U32> & R.Dr} & Loop.Verdict(got, src, e, want) &
    Monitor.Verdict(src, Shift.scan.env(e), mon, got)

def Goal(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat) -> Type:
  @+mode:R.Db -> @+pos:Skip.Place -> @+id:U32 -> @+p:U32 -> @+words:Words -> @+cache:Str.Cache -> @+want:Bool ->
    Good(f, src, e, mon, d, mode, pos, id, p, words, cache, want) -> Output(src, e, mon, want, Drive.run(f, src, wordsAt(mode, pos, id, p, words), cache, e))

def idle.trace.eq(e: Byte.Env, pos: Skip.Place, cache: Str.Cache, +d: Nat,
    small: N.lt(U32.to_nat(Skip.kind(pos)), 3n), state: Drive.CacheReady(d, cache, e)) ->
    {At(Resume.text(pos), Skip.kind(pos), cache, e) == Skip.answer(Shift.scan.env(e), pos) : Bool}:
  Byte.Env{+prog, +fuel, +wb, _, _, _, +cap, _} = e
  Skip.Place{+s, _, _, +k} = pos
  Str.Cache{+log, +a, +tab, +keys, +n} = cache
  %Equal.sym(R.Sk, T.read(R.Sk, a, k), R.dk.key(k, Nil{}), Rows.read(k, a, Str.cache.rows(log, a, tab, d, n, cap, keys, prog, fuel, wb, state), small)) :
    {Trace.trace(s, _, prog, fuel, wb) == Trace.trace(s, R.dk.key(k, Nil{}), prog, fuel, wb) : Bool}
  {==}

def idle.trace(+e: Byte.Env, +pos: Skip.Place, +cache: Str.Cache, +d: Nat, +want: Bool,
    small: N.lt(U32.to_nat(Skip.kind(pos)), 3n), state: Drive.CacheReady(d, cache, e),
    answer: {Skip.answer(Shift.scan.env(e), pos) == want : Bool}) ->
    {At(Resume.text(pos), Skip.kind(pos), cache, e) == want : Bool}:
  +actual = Skip.answer(Shift.scan.env(e), pos)
  Equal.trans(Bool, At(Resume.text(pos), Skip.kind(pos), cache, e), actual, want, idle.trace.eq(e, pos, cache, d, small, state), answer)

def words.resume(+src: Input.Source, +pos: Skip.Place, +b: U32, +entry: U32) -> Words:
  Words{b, primed.word(src, pos), entry}

def resume.run(+f: Nat, +src: Input.Source, +e: Byte.Env, +mode: R.Db, pos: Skip.Place, +p: U32, +b: U32, +entry: U32, cache: Str.Cache) ->
    {Resume.run(Resume.Resume{f, mode, pos, p}, src, e, b, (T.reify(U32, Drive.table(cache)), entry), T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache)) ==
      Drive.run(f, src, wordsAt(mode, pos, Skip.kind(pos), p, words.resume(src, pos, b, entry)), cache, e) : Array<U32> & R.Dr}:
  Skip.Place{+s, +q, +i, +k} = pos
  Str.Cache{+log, +a, +tab, +keys, +n} = cache
  +current = {Str.Cache{log, a, tab, keys, n} : Str.Cache}
  +cursor = {Skip.Place{s, q, i, k} : Skip.Place}
  %T.tree_get(U32, Idle.tree(Input.source.whole(src)), (i >> 2n : U32)) :
    {Byte.run(f, mode, R.Dzb0{}, _, (T.reify(U32, tab), entry), T.reify(R.Sk, a), keys, n, Byte.Pos{i, k, p, b}, e) ==
      Drive.run(f, src, wordsAt(mode, cursor, k, p, words.resume(src, cursor, b, entry)), current, e) : Array<U32> & R.Dr}
  {==}

def ready.active(flag: Bool, +src: Input.Source, +pos: Skip.Place, +on: Bool, eq: Advance.More(src, pos, flag)) ->
    Advance.Active(Resume.ready.mode(flag), src, pos, Skip.kind(pos), on):
  match flag:
    case True{}:
      eq
    case False{}:
      eq

def ready.words(flag: Bool, +src: Input.Source, +pos: Skip.Place, +p: U32, +b: U32, +entry: U32, +cache: Str.Cache) ->
    Observed(Resume.ready.mode(flag), src, pos, Skip.kind(pos), p, words.resume(src, pos, b, entry), cache):
  match flag:
    case True{}:
      {==}
    case False{}:
      Unit{}

def ready.live(+d: Nat, +pos: Skip.Place, cache: Str.Cache, e: Byte.Env, small: N.lt(U32.to_nat(Skip.kind(pos)), 3n),
    state: Drive.CacheReady(d, cache, e)) ->
    N.lt(U32.to_nat(Skip.kind(pos)), U32.to_nat(Drive.cache.count(cache))):
  Str.Cache{+log, +a, +tab, +keys, +n} = cache
  Byte.Env{+prog, +fuel, +wb, _, _, _, +cap, _} = e
  N.lt_of_lt_of_le(U32.to_nat(Skip.kind(pos)), 3n, U32.to_nat(n), small,
    Str.cache.lower(log, a, tab, d, n, cap, keys, prog, fuel, wb, state))

def ready.next(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db, +pos: Skip.Place, +p: U32, +b: U32, +entry: U32,
    +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d), len: {Learn.length(e) == Input.source.len(src) : U32},
    +state: Drive.CacheReady(d, cache, e), good: Resume.Good(src, e, Resume.Resume{f, mode, pos, p}, want),
    phase: Resume.Phase(e, Resume.Resume{f, mode, pos, p}),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, pos, T.read(R.Sk, Drive.cache.rows(cache), Skip.kind(pos)), p)) ->
    Output(src, e, mon, want, Resume.run(Resume.Resume{f, mode, pos, p}, src, e, b,
      (T.reify(U32, Drive.table(cache)), entry), T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache))):
  (ok, (answer, (saved, budget))) = good
  (+small, +eq) = phase
  +id = Skip.kind(pos)
  +words = words.resume(src, pos, b, entry)
  +flag = U32.is_lt(Skip.index(pos), Learn.length(e))
  +next = Resume.ready.mode(flag)
  +observed : Advance.More(src, pos, flag) = (
    %len : {U32.is_lt(Skip.index(pos), _) == flag : Bool}
    {==})
  -from = Resume.run(Resume.Resume{f, mode, pos, p}, src, e, b, (T.reify(U32, Drive.table(cache)), entry),
    T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache))
  -to = Drive.run(f, src, wordsAt(mode, pos, id, p, words), cache, e)
  %Equal.sym(Array<U32> & R.Dr, from, to, resume.run(f, src, e, mode, pos, p, b, entry, cache)) : Output(src, e, mon, want, _)
  %Equal.sym(R.Db, mode, next, eq) : Output(src, e, mon, want, Drive.run(f, src, wordsAt(_, pos, id, p, words), cache, e))
  below(next, pos, id, p, words, cache, want,
    ((state, (ready.live(d, pos, cache, e, small, state), (Advance.after.scan(src, e, pos, ok), (ready.active(flag, src, pos, Advance.enabled(e), observed),
      (ready.words(flag, src, pos, p, b, entry, cache), (saved, (idle.trace(e, pos, cache, d, want, small, state, answer),
        (%eq : N.le(Fuel.cost(Resume.remaining(src, pos), Fuel.overhead(_)), f); budget)))))))), check))

def choose.goal(still: Bool, +f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat,
    short: Goal(f, src, e, mon, d), long: Goal(1n+f, src, e, mon, d)) ->
    Goal(Bool.pick(Nat, still, 1n+f, f), src, e, mon, d):
  match still:
    case False{}:
      short
    case True{}:
      long

def skip.at(+f: Nat, +g: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db, +pos: Skip.Place, +p: U32,
    +b: U32, +entry: U32, +cache: Str.Cache, +want: Bool, short: Goal(f, src, e, mon, d), long: Goal(1n+f, src, e, mon, d),
    len: {Learn.length(e) == Input.source.len(src) : U32}, state: Drive.CacheReady(d, cache, e),
    good: Resume.Good(src, e, Resume.Resume{g, mode, pos, p}, want), phase: Resume.Phase(e, Resume.Resume{g, mode, pos, p}),
    which: Resume.FuelAt(f, Resume.Resume{g, mode, pos, p}),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, pos, T.read(R.Sk, Drive.cache.rows(cache), Skip.kind(pos)), p)) ->
    Output(src, e, mon, want, Resume.run(Resume.Resume{g, mode, pos, p}, src, e, b, (T.reify(U32, Drive.table(cache)), entry),
      T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache))):
  (+still, +fuel) = which
  +h = Bool.pick(Nat, still, 1n+f, f)
  %Equal.sym(Nat, g, h, fuel) : Output(src, e, mon, want, Resume.run(Resume.Resume{_, mode, pos, p}, src, e, b,
    (T.reify(U32, Drive.table(cache)), entry), T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache)))
  ready.next(h, src, e, mon, d, mode, pos, p, b, entry, cache, want, choose.goal(still, f, src, e, mon, d, short, long), len, state,
    (%fuel : Resume.Good(src, e, Resume.Resume{_, mode, pos, p}, want); good), phase, check)

def skip.data(+src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +from: Skip.Place, +old: U32, next: Resume.Resume,
    +a: T.Tree<R.Sk>, +rows: Rows.Rows(a), +small: N.lt(U32.to_nat(Skip.kind(from)), 3n),
    +phase: Resume.Phase(e, next), moved: Resume.Progress(src, e, from, old, next),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, from, T.read(R.Sk, a, Skip.kind(from)), old)) ->
    Monitor.DataAt(src, Shift.scan.env(e), mon, Resume.place(next), T.read(R.Sk, a, Skip.kind(Resume.place(next))), Resume.saved(next)):
  Resume.Resume{_, _, +pos, +p} = next
  (limit, _) = phase
  (+motion, (how, index)) = moved
  %Equal.sym(U32, p, Resume.restart(motion, pos, old), index) :
    Monitor.DataAt(src, Shift.scan.env(e), mon, pos, T.read(R.Sk, a, Skip.kind(pos)), _)
  Monitor.on.skip(motion, src, Shift.scan.env(e), mon, from, pos, old, a, Rows.read(Skip.kind(from), a, rows, small),
    Rows.read(Skip.kind(pos), a, rows, limit), how, check)

def skip.use(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +b: U32, +entry: U32, +cache: Str.Cache, +want: Bool, -got: Array<U32> & R.Dr,
    short: Goal(f, src, e, mon, d), long: Goal(1n+f, src, e, mon, d), len: {Learn.length(e) == Input.source.len(src) : U32},
    state: Drive.CacheReady(d, cache, e), +from: Skip.Place, +old: U32,
    rows: Rows.Rows(Drive.cache.rows(cache)), small: N.lt(U32.to_nat(Skip.kind(from)), 3n),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, from, T.read(R.Sk, Drive.cache.rows(cache), Skip.kind(from)), old),
    shifted: Resume.ResultAt(f, src, e, from, old, want, b,
      (T.reify(U32, Drive.table(cache)), entry), T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache), got)) ->
    Output(src, e, mon, want, got):
  (Resume.Resume{+g, +mode, +pos, +p}, (good, (+phase, (which, (progress, eq))))) = shifted
  +next = {Resume.Resume{g, mode, pos, p} : Resume.Resume}
  %Equal.sym(Array<U32> & R.Dr, got, Resume.run(next, src, e, b, (T.reify(U32, Drive.table(cache)), entry),
    T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache)), eq) : Output(src, e, mon, want, _)
  skip.at(f, g, src, e, mon, d, mode, pos, p, b, entry, cache, want, short, long, len, state, good, phase, which,
    skip.data(src, e, mon, from, old, next, Drive.cache.rows(cache), rows, small, phase, progress, check))

def skip.next(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +pos: Skip.Place, +id: U32, +p: U32, words: Words,
    cache: Str.Cache, +want: Bool, short: Goal(f, src, e, mon, d), long: Goal(1n+f, src, e, mon, d),
    +len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src),
    good: Good(3n+f, src, e, mon, d, R.DbSkip{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(3n+f, src, wordsAt(R.DbSkip{}, pos, id, p, words), cache, e)):
  Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
  Words{+b, +wn, +entry} = words
  Str.Cache{+log, +a, +t, +keys, +n} = cache
  ((+state, (_, (ok, ((more, (+small, (+same, on))), (_, (saved, (trace, budget))))))), check) = good
  +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
  +k = Skip.kind(pos)
  +i = Skip.index(pos)
  +s = Resume.text(pos)
  +current = {Str.Cache{log, a, t, keys, n} : Str.Cache}
  -rt = {(T.reify(U32, t), entry) : Array<U32> & U32}
  -sts = T.reify(R.Sk, a)
  -ra = {(Skip.buffer(src), wn) : Array<U32> & U32}
  +idle : N.lt(U32.to_nat(k), 3n) = (%same : N.lt(U32.to_nat(_), 3n); small)
  before : {Skip.answer(Shift.scan.env(env), pos) == want : Bool} = (
    %idle.trace.eq(env, pos, current, d, idle, state) : {_ == want : Bool}
    %same : {At(s, _, current, env) == want : Bool}
    trace)
  more0 : {U32.is_lt(i, lenb) == True{} : Bool} = (
    %Equal.sym(U32, lenb, Input.source.len(src), len) : {U32.is_lt(i, _) == True{} : Bool}
    more)
  phase : Resume.Phase(env, Resume.Resume{1n+f, R.DbPrime{}, pos, p}) = (
    idle, (%Equal.sym(Bool, U32.is_lt(i, lenb), True{}, more0) : {R.DbPrime{} == Resume.ready.mode(_) : R.Db}; {==}))
  %Equal.sym(U32, id, k, same) : Output(src, env, mon, want,
    Shift.skip.run(2n+f, ra, rt, sts, keys, n, Byte.Pos{i, _, p, b}, env))
  -got = Shift.skip.run(2n+f, ra, rt, sts, keys, n, Byte.Pos{i, k, p, b}, env)
  skip.use(f, src, env, mon, d, b, entry, current, want, got, short, long, len, state, pos, p,
    Str.cache.rows(log, a, t, d, n, cap, keys, prog, cfuel, wb, state), idle,
    (%same : Monitor.DataAt(src, Shift.scan.env(env), mon, pos, T.read(R.Sk, a, _), p); check),
    Resume.resume(f, src, env, pos, p, b, wn, want, rt, sts, keys, n, len, bounds, Advance.require.scan(src, env, pos, on, ok), before, saved, budget, phase))

def words.read(+src: Input.Source, +pos: Skip.Place, +id: U32, +cache: Str.Cache) -> Words:
  +t = Idle.tree(Input.source.whole(src))
  +i = Skip.index(pos)
  +b = Packed.peek(t, i)
  Words{b, T.read(U32, t, ((i + 1) >> 2n : U32)), T.read(U32, Drive.table(cache), Col.offset(id, b))}

def prime.next(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +pos: Skip.Place, +id: U32, +p: U32, words: Words,
    +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    good: Good(1n+f, src, e, mon, d, R.DbPrime{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbPrime{}, pos, id, p, words), cache, e)):
  Words{+b, +wn, +entry} = words
  ((state, (live, (cursor, (more, (word, (saved, (trace, fuel))))))), check) = good
  +i = Skip.index(pos)
  +t = Idle.tree(Input.source.whole(src))
  +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +fields = words.read(src, pos, id, cache)
  -after = Drive.run(f, src, Drive.read(t, Drive.table(cache), point), cache, e)
  %Equal.sym(U32, wn, primed.word(src, pos), word) : Output(src, e, mon, want,
    Drive.run(1n+f, src, Drive.Round{R.DbPrime{}, point, _, entry}, cache, e))
  -start = Drive.run(1n+f, src, Drive.Round{R.DbPrime{}, point, primed.word(src, pos), entry}, cache, e)
  %Equal.sym(Array<U32> & R.Dr, start, after, Drive.prime(f, src, point, cache, e, entry)) : Output(src, e, mon, want, _)
  below(R.DbRead{}, pos, id, p, fields, cache, want,
    ((state, (live, (cursor, (more, ({==}, (saved, (trace, Drive.prime.budget(Resume.remaining(src, pos), f, fuel)))))))), check))

def end.result(hit: Bool, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +p: U32, +want: Bool,
    trace: {hit == want : Bool}, saved: Loop.Saved(src, e, p, want), caps: Monitor.Verdict(src, Shift.scan.env(e), mon, R.dr.end(hit, p))) ->
    Output(src, e, mon, want, (Skip.buffer(src), R.dr.end(hit, p))):
  match hit:
    case False{}:
      (R.DNo{}, ({==}, (trace, caps)))
    case True{}:
      (R.DHit{p}, ({==}, ((trace, saved), caps)))

def end.at(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +p: U32, +id: U32, +q: U32, +i: U32, +k: U32, words: Words, cache: Str.Cache, +want: Bool,
    trace: {At(SNil{}, id, cache, e) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Skip.Place{SNil{}, q, i, k}, T.read(R.Sk, Drive.cache.rows(cache), id), p)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbEnd{}, Skip.Place{SNil{}, q, i, k}, id, p, words), cache, e)):
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = e
  Words{+b, +wn, +entry} = words
  Str.Cache{_, +a, +tab, +keys, +n} = cache
  +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  +row = T.read(R.Sk, a, id)
  +hit = R.dt.hit(R.dfa.go(prog, fuel, row, None{}))
  -buffer = Skip.buffer(src)
  %T.tree_get(R.Sk, a, id) : Output(src, env, mon, want, R.dfab.end(_, buffer, p, prog, fuel))
  end.result(hit, src, env, mon, p, want, trace, saved,
    Monitor.on.eof(hit, src, Shift.scan.env(env), mon, q, i, k, row, p, {==}, check))

def end.next(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, pos: Skip.Place, +id: U32, +p: U32, +words: Words,
    +cache: Str.Cache, +want: Bool, bounds: Input.Bound(src),
    good: Good(1n+f, src, e, mon, d, R.DbEnd{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbEnd{}, pos, id, p, words), cache, e)):
  Skip.Place{+s, +q, +i, +k} = pos
  match s:
    case SNil{}:
      ((_, (_, (_, (_, (_, (saved, (trace, _))))))), check) = good
      end.at(f, src, e, mon, p, id, q, i, k, words, cache, want, trace, saved, check)
    case SCon{Chr{+c}, +tail}:
      ((_, (_, ((at, _), (ended, _)))), check) = good
      +cur = {Skip.Place{SCon{Chr{c}, tail}, q, i, k} : Skip.Place}
      +actual = U32.is_lt(i, Input.source.len(src))
      Empty.absurd(Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbEnd{}, cur, id, p, words), cache, e)),
        B.true_ne_false()(Equal.trans(Bool, True{}, actual, False{},
          Equal.sym(Bool, actual, True{}, Loop.next.flag(src, c, tail, q, i, bounds, at)), ended)))

def exhausted(+src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db, +pos: Skip.Place, +id: U32, +p: U32, +words: Words,
    +cache: Str.Cache, +want: Bool, good: Good(0n, src, e, mon, d, mode, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(0n, src, wordsAt(mode, pos, id, p, words), cache, e)):
  Byte.Env{_, _, _, _, _, _, _, _} = e
  Words{_, _, _} = words
  Str.Cache{_, _, _, _, _} = cache
  ((_, (_, (_, (_, (_, (saved, _)))))), check) = good
  (_, keep) = check
  (R.DFull{p}, ({==}, (saved, Monitor.on.full(src, Shift.scan.env(e), mon, p, keep))))

def full.next(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +pos: Skip.Place, +id: U32, +p: U32, words: Words,
    cache: Str.Cache, +want: Bool, good: Good(1n+f, src, e, mon, d, R.DbFull{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbFull{}, pos, id, p, words), cache, e)):
  Byte.Env{_, _, _, _, _, _, _, _} = e
  Words{_, _, _} = words
  Str.Cache{_, _, _, _, _} = cache
  ((_, (_, (_, (_, (_, (saved, _)))))), check) = good
  (_, keep) = check
  (R.DFull{p}, ({==}, (saved, Monitor.on.full(src, Shift.scan.env(e), mon, p, keep))))

def observed.next(full: Bool, more: Bool, skip: Bool, +ready: R.Db, +src: Input.Source, +pos: Skip.Place, +id: U32, +p: U32,
    +words: Words, +cache: Str.Cache, obs: Observed(ready, src, pos, id, p, words, cache)) ->
    Observed(Bool.pick(R.Db, full, R.DbFull{}, Bool.pick(R.Db, more, Bool.pick(R.Db, skip, R.DbSkip{}, ready), R.DbEnd{})),
      src, pos, id, p, words, cache):
  match full more skip:
    case True{} _ _:
      Unit{}
    case False{} False{} _:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case False{} True{} False{}:
      obs

def trace.checked(+s: String, +key: R.Sk, e: Byte.Env, +want: Bool, trace: {Byte.trace(s, key, e) == want : Bool}) ->
    {Loop.trace.at(s, key, e) == want : Bool}:
  Byte.Env{_, _, _, _, _, _, _, _} = e
  trace

def continued(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +p: U32,
    +dst: U32, +sk: Bool, +ready: R.Db, +words: Words, +cache: Str.Cache, +step: R.Dt, +want: Bool,
    below: Goal(f, src, e, mon, d), len: {Learn.length(e) == Input.source.len(src) : U32}, +state: Drive.CacheReady(d, cache, e),
    live: N.lt(U32.to_nat(dst), U32.to_nat(Drive.cache.count(cache))), next: Advance.Next(src, e, s, c, q, i),
    +rows: Rows.Rows(Drive.cache.rows(cache)),
    +key: {T.read(R.Sk, Drive.cache.rows(cache), dst) == Key.target(step, Shift.word.boundaries(e), c) : R.Sk},
    +trace: {At(s, dst, cache, e) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    can: Advance.More(src, Advance.destination(s, c, q, i, e), True{}) -> Advance.Active(ready, src, Advance.destination(s, c, q, i, e), dst, Advance.enabled(e)),
    allow: {sk == True{} : Bool} -> {Advance.enabled(e) == True{} : Bool},
    seen: Observed(ready, src, Advance.destination(s, c, q, i, e), dst, Bool.pick(U32, U32.is_le(dst, 2), (i + R.u8w(c) : U32), p), words, cache),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Advance.destination(s, c, q, i, e), T.read(R.Sk, Drive.cache.rows(cache), dst),
      Bool.pick(U32, U32.is_le(dst, 2), (i + R.u8w(c) : U32), p)),
    budget: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), (i + R.u8w(c) : U32)),
      Fuel.overhead(R.dfa.mode(dst, (i + R.u8w(c) : U32), Learn.length(e), sk, ready))), f)) ->
    Output(src, e, mon, want, Drive.run(f, src, wordsAt(R.dfa.mode(dst, (i + R.u8w(c) : U32), Learn.length(e), sk, ready),
      Advance.destination(s, c, q, i, e), dst, Bool.pick(U32, U32.is_le(dst, 2), (i + R.u8w(c) : U32), p), words), cache, e)):
  (ok, (at, _)) = next
  +pos = Advance.destination(s, c, q, i, e)
  +j = (i + R.u8w(c) : U32)
  +p2 = Bool.pick(U32, U32.is_le(dst, 2), j, p)
  +mode = R.dfa.mode(dst, j, Learn.length(e), sk, ready)
  active : Advance.Active(mode, src, pos, dst, Advance.enabled(e)) = (
    %Equal.sym(U32, Learn.length(e), Input.source.len(src), len) : Advance.Active(R.dfa.mode(dst, j, _, sk, ready), src, pos, dst, Advance.enabled(e))
    Advance.mode(src, pos, dst, sk, ready, Advance.enabled(e), can, Advance.idle.key(e, Drive.cache.rows(cache), s, c, q, i, dst, step, rows, key), allow))
  obs = observed.next(U32.is_eq(dst, R.seed.id()), U32.is_lt(j, Learn.length(e)), sk && U32.is_le(dst, 2), ready, src, pos, dst, p2, words, cache, seen)
  saved2 = Loop.save.choose(U32.is_le(dst, 2), src, e, Drive.cache.rows(cache), p, j, (q + 1 : U32), s, c, dst, step, want,
    {==}, rows, key, at, trace.checked(s, T.read(R.Sk, Drive.cache.rows(cache), dst), e, want, trace), saved)
  below(mode, pos, dst, p2, words, cache, want, ((state, (live, (ok, (active, (obs, (saved2, (trace, budget))))))), check))

def advanced.left(+src: Input.Source, +e: Byte.Env, +s: String, +c: U32, +q: U32, +i: U32, next: Advance.Next(src, e, s, c, q, i)) ->
    N.le(1n+Resume.remaining(src, Advance.destination(s, c, q, i, e)), Fuel.remaining(Input.source.len(src), i)):
  (_, (_, rest)) = next
  rest

def cached.raw(+row: R.Sk, +c: U32, e: Byte.Env) -> R.Dt:
  Byte.Env{prog, cfuel, _, _, _, _, _, _} = e
  R.dfa.go(prog, cfuel, row, Some{Chr{c}})

def edge.check(+src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +s: String, +c: U32, +q: U32, +i: U32, +k: U32, +p: U32,
    +row: R.Sk, +states: T.Tree<R.Sk>, +dst: U32, +dt: R.Dt, rows: Rows.Rows(states),
    key: {T.read(R.Sk, states, dst) == Key.target(dt, Shift.word.boundaries(e), c) : R.Sk},
    exact: {dt == cached.raw(row, c, e) : R.Dt}, no: {R.dt.hit(dt) == False{} : Bool},
    next: Advance.Next(src, e, s, c, q, i),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Skip.Place{SCon{Chr{c}, s}, q, i, k}, row, p)) ->
    Monitor.DataAt(src, Shift.scan.env(e), mon, Advance.destination(s, c, q, i, e), T.read(R.Sk, states, dst),
      Bool.pick(U32, U32.is_le(dst, 2), (i + R.u8w(c) : U32), p)):
  Byte.Env{+prog, +cfuel, +wb, +m, +sets, _, _, _} = e
  (_, (at, _)) = next
  Monitor.on.edge(src, Skip.Engine{prog, cfuel, wb, m, sets}, mon, s, q, i, (i + R.u8w(c) : U32), c, k, p, row, states, dst, dt, rows,
    key, Equal.sym(R.Dt, dt, R.dfa.go(prog, cfuel, row, Some{Chr{c}}), exact), no, at, check)

def warm.round(+src: Input.Source, +s: String, +j: U32, +q: U32, +k: U32, +dst: U32, +p: U32, +cache: Str.Cache, e: Byte.Env) -> Drive.Round:
  Byte.Env{_, _, _, +m, _, +sk, _, +len} = e
  +pos = {Skip.Place{s, q, j, k} : Skip.Place}
  +b = Packed.peek(Idle.tree(Input.source.whole(src)), j)
  wordsAt(R.dfa.mode(dst, j, len, sk && Bool.not(R.asc.has(b, m)), R.DbRead{}), pos, dst,
    Bool.pick(U32, U32.is_le(dst, 2), j, p), words.read(src, pos, dst, cache))

def warm.step(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +dst: U32, cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src),
    +state: Drive.CacheReady(d, cache, e), old: Advance.PlaceOK(src, e, Skip.Place{SCon{Chr{c}, s}, q, i, k}),
    live: N.lt(U32.to_nat(dst), U32.to_nat(Drive.cache.count(cache))),
    +key: {T.read(R.Sk, Drive.cache.rows(cache), dst) == Byte.target(T.read(R.Sk, Drive.cache.rows(cache), id), c, e) : R.Sk},
    trace: {At(s, dst, cache, e) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    budget: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), i), 3n), 1n+f),
    width: {R.u8w(c) == 1 : U32}, no: Byte.rejects(T.read(R.Sk, Drive.cache.rows(cache), id), c, e),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Skip.Place{SCon{Chr{c}, s}, q, i, k}, T.read(R.Sk, Drive.cache.rows(cache), id), p)) ->
    Output(src, e, mon, want, Drive.run(f, src, Drive.warm.next(Idle.tree(Input.source.whole(src)), Drive.table(cache), dst, Byte.Pos{i, id, p, c}, e), cache, e)):
  Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
  Str.Cache{+log, +a, +tab, +keys, +n} = cache
  +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
  +cache0 = {Str.Cache{log, a, tab, keys, n} : Str.Cache}
  +at = Advance.destination(s, c, q, i, env)
  +j = Skip.index(at)
  +t = Idle.tree(Input.source.whole(src))
  +gate = sk && Bool.not(R.asc.has(Packed.peek(t, j), m))
  +mode = R.dfa.mode(dst, j, lenb, gate, R.DbRead{})
  +words = words.read(src, at, dst, cache0)
  +next = Advance.advance(src, env, s, c, q, i, k, bounds, old)
  +step = R.dfa.go(prog, cfuel, T.read(R.Sk, a, id), Some{Chr{c}})
  %width : Output(src, env, mon, want, Drive.run(f, src,
    warm.round(src, s, (i + _ : U32), (q + 1 : U32), R.dk.of(wb, c), dst, p, cache0, env), cache0, env))
  continued(f, src, env, mon, d, s, c, q, i, p, dst, gate, R.DbRead{}, words, cache0, step, want, below, len, state, live, next,
    Str.cache.rows(log, a, tab, d, n, cap, keys, prog, cfuel, wb, state), key, trace, saved, h => h,
    yes => B.eq_true_of_and_left(sk, Bool.not(R.asc.has(Packed.peek(t, j), m)), yes), {==},
    edge.check(src, env, mon, s, c, q, i, k, p, T.read(R.Sk, a, id), a, dst, step,
      Str.cache.rows(log, a, tab, d, n, cap, keys, prog, cfuel, wb, state), key, {==}, no, next, check),
    Advance.budget(Fuel.remaining(Input.source.len(src), i), Resume.remaining(src, at), 2n, mode, f,
      advanced.left(src, env, s, c, q, i, next), budget))

def read.cold(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +pos: Skip.Place, +id: U32, +p: U32, +cache: Str.Cache, +want: Bool,
    below: Goal(f, src, e, mon, d), good: Good(1n+f, src, e, mon, d, R.DbRead{}, pos, id, p, words.read(src, pos, id, cache), cache, want)) ->
    Output(src, e, mon, want, Drive.run(f, src, Drive.cold(Idle.tree(Input.source.whole(src)), Drive.table(cache),
      Byte.Pos{Skip.index(pos), id, p, Packed.peek(Idle.tree(Input.source.whole(src)), Skip.index(pos))}), cache, e)):
  ((state, (live, (ok, (more, (_, (saved, (trace, budget))))))), check) = good
  +t = Idle.tree(Input.source.whole(src))
  +i = Skip.index(pos)
  +fields = {Words{Packed.peek(t, i), T.read(U32, t, ((i + 1) >> 2n : U32)), T.read(U32, Drive.table(cache), 0)} : Words}
  below(R.DbLearn{}, pos, id, p, fields, cache, want,
    ((state, (live, (ok, (more, (Unit{}, (saved, (trace, Drive.cold.budget(Resume.remaining(src, pos), f, budget)))))))), check))

def read.accept(f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +p: U32, +want: Bool, yes: {True{} == want : Bool},
    saved: Loop.Saved(src, e, p, want), keep: Monitor.Saved(src, Shift.scan.env(e), mon, p)) ->
    Output(src, e, mon, want, (Skip.buffer(src), Terminal.hit.result(f, p))):
  match f:
    case 0n:
      (R.DFull{p}, ({==}, (saved, Monitor.on.full(src, Shift.scan.env(e), mon, p, keep))))
    case 1n+_:
      (R.DHit{p}, ({==}, ((yes, saved), Monitor.on.hit(src, Shift.scan.env(e), mon, p, keep))))

def read.use(edge: Table.Edge, +f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +cache: Str.Cache, +want: Bool, -got: Array<U32> & R.Dr,
    below: Goal(f, src, e, mon, d), len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src),
    width: {R.u8w(Packed.peek(Idle.tree(Input.source.whole(src)), i)) == 1 : U32},
    good: Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{Packed.peek(Idle.tree(Input.source.whole(src)), i)}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want),
    proof: Byte.Refined(edge, f, Idle.tree(Input.source.whole(src)), T.read(U32, Idle.tree(Input.source.whole(src)), ((i + 1) >> 2n : U32)),
      Drive.table(cache), Drive.cache.rows(cache), Drive.cache.keys(cache), Drive.cache.count(cache), i, id, p,
      Packed.peek(Idle.tree(Input.source.whole(src)), i), s, T.read(U32, Drive.table(cache), Col.offset(id, Packed.peek(Idle.tree(Input.source.whole(src)), i))), e, got)) ->
    Output(src, e, mon, want, got):
  match edge:
    case Table.Cold{}:
      Input.Source{+whole, +lenb, +lim} = src
      Str.Cache{+log, +a, +tab, +keys, +n} = cache
      +src0 = {Input.Source{whole, lenb, lim} : Input.Source}
      +t = Idle.tree(whole)
      +b = Packed.peek(t, i)
      +pos = {Skip.Place{SCon{Chr{b}, s}, q, i, k} : Skip.Place}
      +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
      +current = {Str.Cache{log, a, tab, keys, n} : Str.Cache}
      -after = Drive.cold.arrays(f, src0, point, current, e)
      %Equal.sym(Array<U32> & R.Dr, got, after, proof) : Output(src0, e, mon, want, _)
      %Drive.cold.followed(f, src0, point, current, e) : Output(src0, e, mon, want, _)
      read.cold(f, src0, e, mon, d, pos, id, p, current, want, below, good)
    case Table.Accept{}:
      ((_, (_, (_, (_, (_, (saved, (trace, _))))))), check) = good
      (_, keep) = check
      (eq, hit) = proof
      +b = Packed.peek(Idle.tree(Input.source.whole(src)), i)
      +at = At(SCon{Chr{b}, s}, id, cache, e)
      %Equal.sym(Array<U32> & R.Dr, got, (Skip.buffer(src), Terminal.hit.result(f, p)), eq) : Output(src, e, mon, want, _)
      read.accept(f, src, e, mon, p, want, Equal.trans(Bool, True{}, at, want, Equal.sym(Bool, at, True{}, hit), trace), saved, keep)
    case Table.Step{+dst}:
      ((+state, (_, (ok, (_, (_, (saved, (trace, budget))))))), check) = good
      (eq, (follows, (live, (key, no)))) = proof
      +t = Idle.tree(Input.source.whole(src))
      +b = Packed.peek(t, i)
      +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
      +old = At(SCon{Chr{b}, s}, id, cache, e)
      +new = At(s, dst, cache, e)
      -after = Byte.follow(f, True{}, False{}, dst, Skip.buffer(src), T.read(U32, t, ((i + 1) >> 2n : U32)),
        T.reify(U32, Drive.table(cache)), T.reify(R.Sk, Drive.cache.rows(cache)), Drive.cache.keys(cache), Drive.cache.count(cache), point, e)
      -run = Drive.run(f, src, Drive.warm.next(t, Drive.table(cache), dst, point, e), cache, e)
      %Equal.sym(Array<U32> & R.Dr, got, after, eq) : Output(src, e, mon, want, _)
      %Equal.sym(Array<U32> & R.Dr, after, run, Drive.warm.followed(f, src, dst, point, cache, e)) : Output(src, e, mon, want, _)
      warm.step(f, src, e, mon, d, s, b, q, i, k, id, p, dst, cache, want, below, len, bounds, state, ok, live, key,
        Equal.trans(Bool, new, old, want, Equal.sym(Bool, old, new, follows), trace), saved, budget, width, no, check)

def Fixed(+src: Input.Source, +e: Byte.Env, +d: Nat, +limit: Nat) -> Data:
  +Sigma<Input.Bound(src), _ => +Sigma<{Learn.length(e) == Input.source.len(src) : U32}, _ =>
    +Sigma<{limit == L.pow2(32n) : Nat}, _ => +Sigma<N.lt(d, 32n), _ => +Sigma<N.lt(Nat.add(d, 7n), 32n), _ =>
      +Sigma<N.le(U32.to_nat(Drive.capacity(e)), L.pow2(d)), _ => N.lt(Nat.add(U32.to_nat(Drive.capacity(e)), 2n), limit)>>>>>> 

def bounds.of(+src: Input.Source, +e: Byte.Env, +d: Nat, +limit: Nat, fixed: Fixed(src, e, d, limit)) -> Input.Bound(src):
  (bounds, _) = fixed
  bounds

def read.decoded(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src), -got: Array<U32> & R.Dr,
    width: {R.u8w(Packed.peek(Idle.tree(Input.source.whole(src)), i)) == 1 : U32},
    good: Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{Packed.peek(Idle.tree(Input.source.whole(src)), i)}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want),
    decoded: Drive.Edge(f, src, Byte.Pos{i, id, p, 0}, cache, s, e, got)) ->
    Output(src, e, mon, want, got):
  Str.Cache{log, a, tab, keys, n} = cache
  (edge, proof) = decoded
  read.use(edge, f, src, e, mon, d, s, q, i, k, id, p, Str.Cache{log, a, tab, keys, n}, want, got, below, len, bounds, width, good, proof)

def ascii.width(+b: U32, flag: {U32.is_lt(b, 128) == True{} : Bool}) -> {R.u8w(b) == 1 : U32}:
  %Equal.sym(Bool, U32.is_lt(b, 128), True{}, flag) :
    {Bool.pick(U32, _, 1, Bool.pick(U32, U32.is_lt(b, 2048), 2, Bool.pick(U32, U32.is_lt(b, 65536), 3, 4))) == 1 : U32}
  {==}

def read.char(+c: U32, +b: U32, +f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +cache: Str.Cache, +want: Bool, eq: {c == b : U32},
    good: Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want)) ->
    Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{b}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want):
  %eq : Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{_}, s}, q, i, k}, id, p,
    words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want)
  good

def read.wide(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    good: Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want),
    flag: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), i), 128) == False{} : Bool}) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, Drive.read(Idle.tree(Input.source.whole(src)), Drive.table(cache), Byte.Pos{i, id, p, 0}), cache, e)):
  +t = Idle.tree(Input.source.whole(src))
  +point = {Byte.Pos{i, id, p, 0} : Byte.Pos}
  -got = Drive.run(1n+f, src, Drive.read(t, Drive.table(cache), point), cache, e)
  -after = Drive.run(f, src, Drive.cold(t, Drive.table(cache), point), cache, e)
  %Equal.sym(Array<U32> & R.Dr, got, after, Drive.read.wide(f, src, point, cache, e, flag)) : Output(src, e, mon, want, _)
  read.cold(f, src, e, mon, d, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p, cache, want, below, good)

def read.cons(ascii: Bool, +f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    fixed: Fixed(src, e, d, limit), +good: Good(1n+f, src, e, mon, d, R.DbRead{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p,
      words.read(src, Skip.Place{s, q, i, k}, id, cache), cache, want),
    +flag: {U32.is_lt(Packed.peek(Idle.tree(Input.source.whole(src)), i), 128) == ascii : Bool}) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, Drive.read(Idle.tree(Input.source.whole(src)), Drive.table(cache), Byte.Pos{i, id, p, 0}), cache, e)):
  match ascii:
    case False{}:
      read.wide(f, src, e, mon, d, s, c, q, i, k, id, p, cache, want, below, good, flag)
    case True{}:
      (+bounds, (len, (eqLimit, (_, (_, (capFit, capRoom)))))) = fixed
      ((state, (live, ((+at, (+valid, _)), _))), check) = good
      +t = Idle.tree(Input.source.whole(src))
      +b = Packed.peek(t, i)
      +point = {Byte.Pos{i, id, p, 0} : Byte.Pos}
      +d1 = {R.Dc{c, R.u8w(c)} : R.Dc}
      +d2 = {R.Dc{b, 1} : R.Dc}
      +eq = Loop.read.ascii(src, s, c, q, i, bounds, at, flag, Skip.read.cons(src, c, s, q, i, bounds, at, valid))
      char = Equal.cong(R.Dc, U32, R.dc.c, d1, d2, eq)
      -got = Drive.run(1n+f, src, Drive.read(t, Drive.table(cache), point), cache, e)
      read.decoded(f, src, e, mon, d, s, q, i, k, id, p, cache, want, below, len, bounds, got, ascii.width(b, flag),
        read.char(c, b, f, src, e, mon, d, s, q, i, k, id, p, cache, want, char, good),
        Drive.warm.certified(f, src, point, cache, e, s, d, limit, eqLimit, capRoom, capFit, live, flag, state))

def fields(round: Drive.Round) -> Words:
  Drive.Round{_, Byte.Pos{_, _, _, b}, wn, entry} = round
  Words{b, wn, entry}

def read.next(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, pos: Skip.Place, +id: U32, +p: U32, +words: Words,
    +cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d), +fixed: Fixed(src, e, d, limit),
    +good: Good(1n+f, src, e, mon, d, R.DbRead{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbRead{}, pos, id, p, words), cache, e)):
  Skip.Place{+s, +q, +i, +k} = pos
  match s:
    case SNil{}:
      (bounds, _) = fixed
      ((_, (_, ((at, _), (more, _)))), check) = good
      +cur = {Skip.Place{SNil{}, q, i, k} : Skip.Place}
      +actual = U32.is_lt(i, Input.source.len(src))
      Empty.absurd(Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(R.DbRead{}, cur, id, p, words), cache, e)),
        B.false_ne_true()(Equal.trans(Bool, False{}, actual, True{},
          Equal.sym(Bool, actual, False{}, Loop.eof.flag(src, q, i, bounds, at)), more)))
    case SCon{Chr{+c}, +tail}:
      Words{+b, +wn, +entry} = words
      ((_, (_, (_, (_, (seen, _))))), check) = good
      +cur = {Skip.Place{SCon{Chr{c}, tail}, q, i, k} : Skip.Place}
      +t = Idle.tree(Input.source.whole(src))
      +test = Packed.peek(t, i)
      +ready = Drive.read(t, Drive.table(cache), Byte.Pos{i, id, p, 0})
      +old = {Drive.Round{R.DbRead{}, Byte.Pos{i, id, p, b}, wn, entry} : Drive.Round}
      +eq : {old == ready : Drive.Round} = seen
      %Equal.sym(Drive.Round, old, ready, eq) : Output(src, e, mon, want, Drive.run(1n+f, src, _, cache, e))
      read.cons(U32.is_lt(test, 128), f, src, e, mon, d, limit, tail, c, q, i, k, id, p, cache, want, below, fixed,
        (%Equal.cong(Drive.Round, Words, fields, old, ready, eq) :
          Good(1n+f, src, e, mon, d, R.DbRead{}, cur, id, p, _, cache, want); good), {==})

def cached.step(e: Byte.Env, cache: Str.Cache, +id: U32, +c: U32) -> R.Dt:
  Byte.Env{prog, fuel, _, _, _, _, _, _} = e
  Cert.step(Drive.cache.rows(cache), id, c, prog, fuel)

def learned.live(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +b: U32, +dst: U32, before: Str.Cache, after: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src),
    +state: Drive.CacheReady(d, after, e), old: Advance.PlaceOK(src, e, Skip.Place{SCon{Chr{c}, s}, q, i, k}),
    +ok: {U32.is_ne(dst, R.seed.id()) == True{} : Bool},
    +step.cell: Cell.Cell(Drive.cache.rows(after), U32.to_nat(Drive.cache.count(after)), Byte.target(T.read(R.Sk, Drive.cache.rows(before), id), c, e), dst),
    +miss: {R.dt.hit(cached.step(e, before, id, c)) == False{} : Bool},
    trace: {At(SCon{Chr{c}, s}, id, before, e) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Skip.Place{SCon{Chr{c}, s}, q, i, k}, T.read(R.Sk, Drive.cache.rows(before), id), p),
    budget: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), i), 2n), 2n+f)) ->
    Output(src, e, mon, want, Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), False{}, R.u8w(c), dst, Byte.Pos{i, id, p, b}, e), after, e)):
  Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
  Str.Cache{_, +a, _, _, _} = before
  Str.Cache{+log, +rows, +tab, +keys, +n} = after
  (+within, +key) = step.cell
  +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
  +cache = {Str.Cache{log, rows, tab, keys, n} : Str.Cache}
  +at = Advance.destination(s, c, q, i, env)
  +j = Skip.index(at)
  +mode = R.dfa.mode(dst, j, lenb, sk, R.DbPrime{})
  +words = words.resume(src, at, b, 0)
  +next = Advance.advance(src, env, s, c, q, i, k, bounds, old)
  +step = Cert.step(a, id, c, prog, cfuel)
  +oldTrace = Trace.trace(SCon{Chr{c}, s}, T.read(R.Sk, a, id), prog, cfuel, wb)
  +newTrace = Trace.trace(s, T.read(R.Sk, rows, dst), prog, cfuel, wb)
  ans = Equal.trans(Bool, newTrace, oldTrace, want,
    Equal.sym(Bool, oldTrace, newTrace, Trace.step(s, c, T.read(R.Sk, a, id), rows, n, dst, prog, cfuel, wb, miss, (within, key))), trace)
  have = Fuel.stay(Fuel.remaining(Input.source.len(src), i), 2n, 1n, 1n+f, {==}, budget)
  %Equal.sym(Bool, U32.is_ne(dst, R.seed.id()), True{}, ok) : Output(src, env, mon, want,
    Drive.run(f, src, wordsAt(mode, at, dst, Bool.pick(U32, _ && U32.is_le(dst, 2), j, p), words), cache, env))
  continued(f, src, env, mon, d, s, c, q, i, p, dst, sk, R.DbPrime{}, words, cache, step, want, below, len, state, Cell.slot.old(dst, n, within), next,
    Str.cache.rows(log, rows, tab, d, n, cap, keys, prog, cfuel, wb, state), key, ans, saved, h => h, yes => yes, {==},
    edge.check(src, env, mon, s, c, q, i, k, p, T.read(R.Sk, a, id), rows, dst, step,
      Str.cache.rows(log, rows, tab, d, n, cap, keys, prog, cfuel, wb, state), key, {==}, miss, next, check),
    Advance.budget(Fuel.remaining(Input.source.len(src), i), Resume.remaining(src, at), 0n, mode, f, advanced.left(src, env, s, c, q, i, next), have))

def seed.from(flag: Bool, +id: U32, seen: {U32.is_eq(id, R.seed.id()) == flag : Bool},
    same: {Bool.not(flag) == False{} : Bool}) -> {id == R.seed.id() : U32}:
  match flag:
    case False{}:
      Empty.absurd({id == R.seed.id() : U32}, B.true_ne_false()(same))
    case True{}:
      Word.eq.word(id, R.seed.id(), seen)

def Accepting(hit: Bool, +want: Bool) -> Data:
  match hit:
    case True{}:
      {True{} == want : Bool}
    case False{}:
      Unit

def retry.index(pos: Byte.Pos) -> U32:
  Byte.Pos{_, _, p, _} = pos
  p

def learned.done(f: Nat, hit: Bool, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +w: U32, +pos: Byte.Pos, cache: Str.Cache, +want: Bool,
    saved: Loop.Saved(src, e, retry.index(pos), want), yes: Accepting(hit, want), keep: Monitor.Saved(src, Shift.scan.env(e), mon, retry.index(pos))) ->
    Output(src, e, mon, want, Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), hit, w, R.seed.id(), pos, e), cache, e)):
  match f hit e pos cache:
    case 0n _ Byte.Env{_, _, _, _, _, _, _, _} Byte.Pos{_, _, +p, _} Str.Cache{_, _, _, _, _}:
      (R.DFull{p}, ({==}, (saved, Monitor.on.full(src, Shift.scan.env(e), mon, p, keep))))
    case 1n+_ True{} Byte.Env{_, _, _, _, _, _, _, _} Byte.Pos{_, _, +p, _} Str.Cache{_, _, _, _, _}:
      (R.DHit{p}, ({==}, ((yes, saved), Monitor.on.hit(src, Shift.scan.env(e), mon, p, keep))))
    case 1n+_ False{} Byte.Env{_, _, _, _, _, _, _, _} Byte.Pos{_, _, +p, _} Str.Cache{_, _, _, _, _}:
      (R.DFull{p}, ({==}, (saved, Monitor.on.full(src, Shift.scan.env(e), mon, p, keep))))

def learned.branch(hit: Bool, live: Bool, +f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, +b: U32, +dst: U32, +before: Str.Cache, +after: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d),
    len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src), state: Drive.CacheReady(d, after, e),
    old: Advance.PlaceOK(src, e, Skip.Place{SCon{Chr{c}, s}, q, i, k}),
    ok: {U32.is_ne(dst, R.seed.id()) == live : Bool},
    cell: Key.LiveCell(live, Drive.cache.rows(after), U32.to_nat(Drive.cache.count(after)), Byte.target(T.read(R.Sk, Drive.cache.rows(before), id), c, e), dst),
    seen: {R.dt.hit(cached.step(e, before, id, c)) == hit : Bool}, seed: Str.HitSeed(hit, live),
    trace: {At(SCon{Chr{c}, s}, id, before, e) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    check: Monitor.DataAt(src, Shift.scan.env(e), mon, Skip.Place{SCon{Chr{c}, s}, q, i, k}, T.read(R.Sk, Drive.cache.rows(before), id), p),
    budget: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), i), 2n), 2n+f)) ->
    Output(src, e, mon, want, Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), hit, R.u8w(c), dst, Byte.Pos{i, id, p, b}, e), after, e)):
  match hit live:
    case False{} True{}:
      learned.live(f, src, e, mon, d, s, c, q, i, k, id, p, b, dst, before, after, want, below, len, bounds, state, old, ok, cell, seen, trace, saved, check, budget)
    case False{} False{}:
      (_, keep) = check
      +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
      eq = seed.from(U32.is_eq(dst, R.seed.id()), dst, {==}, ok)
      %Equal.sym(U32, dst, R.seed.id(), eq) : Output(src, e, mon, want,
        Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), False{}, R.u8w(c), _, point, e), after, e))
      learned.done(f, False{}, src, e, mon, R.u8w(c), point, after, want, saved, Unit{}, keep)
    case True{} True{}:
      Empty.absurd(Output(src, e, mon, want, Drive.run(f, src,
        Drive.learned.next(Idle.tree(Input.source.whole(src)), True{}, R.u8w(c), dst, Byte.Pos{i, id, p, b}, e), after, e)), B.true_ne_false()(seed))
    case True{} False{}:
      Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
      (_, keep) = check
      +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
      +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
      +head = Trace.trace(SCon{Chr{c}, s}, T.read(R.Sk, Drive.cache.rows(before), id), prog, cfuel, wb)
      +accepted = Trace.hit(s, c, T.read(R.Sk, Drive.cache.rows(before), id), prog, cfuel, wb, seen)
      eq = seed.from(U32.is_eq(dst, R.seed.id()), dst, {==}, ok)
      %Equal.sym(U32, dst, R.seed.id(), eq) : Output(src, env, mon, want,
        Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), True{}, R.u8w(c), _, point, env), after, env))
      learned.done(f, True{}, src, env, mon, R.u8w(c), point, after, want, saved,
        Equal.trans(Bool, True{}, head, want, Equal.sym(Bool, head, True{}, accepted), trace), keep)

def learned.use(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32, +id: U32, +p: U32,
    +b: U32, +wn: U32, +entry: U32, +log: Cert.History, +a: T.Tree<R.Sk>, +tab: T.Tree<U32>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +want: Bool, below: Goal(f, src, e, mon, d), len: {Learn.length(e) == Input.source.len(src) : U32}, bounds: Input.Bound(src),
    good: Good(2n+f, src, e, mon, d, R.DbLearn{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p, Words{b, wn, entry}, Str.Cache{log, a, tab, keys, n}, want),
    +ik: R.Ik, -got: Array<U32> & R.Dr, evidence: Learn.Next(f, log, Idle.tree(Input.source.whole(src)), a, tab, d, n, Byte.Pos{i, id, p, b}, e, c, R.u8w(c), ik, got),
    seed: Str.HitSeed(R.dt.hit(cached.step(e, Str.Cache{log, a, tab, keys, n}, id, c)), U32.is_ne(R.ik.id(ik), R.seed.id()))) ->
    Output(src, e, mon, want, got):
  Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
  ((_, (_, (ok, (_, (_, (saved, (trace, budget))))))), check) = good
  (+out, (eq, (cell, ready))) = evidence
  +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
  +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +before = {Str.Cache{log, a, tab, keys, n} : Str.Cache}
  +dst = R.ik.id(ik)
  +hit = R.dt.hit(Cert.step(a, id, c, prog, cfuel))
  +w = R.u8w(c)
  +outtab = Cert.after(a, tab, id, c, dst, prog, cfuel)
  +after = {Str.Cache{Cert.Learned{log, a, tab, n, id, c, dst}, out, outtab, R.ik.keys(ik), R.ik.n(ik)} : Str.Cache}
  -next = Learn.next(f, w, hit, dst, Skip.buffer(src), T.reify(U32, outtab), T.reify(R.Sk, out), R.ik.keys(ik), R.ik.n(ik), point, env)
  -run = Drive.run(f, src, Drive.learned.next(Idle.tree(Input.source.whole(src)), hit, w, dst, point, env), after, env)
  %Equal.sym(Array<U32> & R.Dr, got, next, eq) : Output(src, env, mon, want, _)
  %Equal.sym(Array<U32> & R.Dr, next, run, Drive.learn.followed(f, src, hit, w, dst, point, after, env)) : Output(src, env, mon, want, _)
  learned.branch(hit, U32.is_ne(dst, R.seed.id()), f, src, env, mon, d, s, c, q, i, k, id, p, b, dst, before, after, want, below, len, bounds,
    ready, ok, {==}, cell, {==}, seed, trace, saved, check, budget)

def read.length(src: Input.Source, +len: U32, +i: U32, +code: R.Dc, eq: {len == Input.source.len(src) : U32}, proof: Input.Read(src, i, code)) ->
    {R.dec(Skip.buffer(src), len, i) == (Skip.buffer(src), code) : Array<U32> & R.Dc}:
  Input.Source{+whole, +n, _} = src
  -a = T.reify(U32, Idle.tree(whole))
  %Equal.sym(U32, len, n, eq) : {R.dec(a, _, i) == (a, code) : Array<U32> & R.Dc}
  proof

def learn.cons(+f: Nat, +src: Input.Source, e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +id: U32, +p: U32, words: Words, cache: Str.Cache, +want: Bool, below: Goal(f, src, e, mon, d), fixed: Fixed(src, e, d, limit),
    +good: Good(2n+f, src, e, mon, d, R.DbLearn{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(2n+f, src, wordsAt(R.DbLearn{}, Skip.Place{SCon{Chr{c}, s}, q, i, k}, id, p, words), cache, e)):
  Input.Source{+whole, +nbytes, +bound} = src
  Byte.Env{+prog, +cfuel, +wb, +m, +xs, +sk, +cap, +lenb} = e
  Words{+b, +wn, +entry} = words
  Str.Cache{+log, +a, +tab, +keys, +n} = cache
  (+bounds, (+len, (_, (dep, (tableDep, (fit, _)))))) = fixed
  ((state, (live, ((at, (valid, _)), _))), check) = good
  +source = {Input.Source{whole, nbytes, bound} : Input.Source}
  +env = {Byte.Env{prog, cfuel, wb, m, xs, sk, cap, lenb} : Byte.Env}
  +point = {Byte.Pos{i, id, p, b} : Byte.Pos}
  +t = Idle.tree(whole)
  +w = R.u8w(c)
  +step = Cert.step(a, id, c, prog, cfuel)
  +key = Key.target(step, wb, c)
  +ik = Learn.intern(a, keys, n, cap, id, c, prog, cfuel, wb)
  rd = read.length(source, lenb, i, R.Dc{c, w}, len, Skip.read.cons(source, c, s, q, i, bounds, at, valid))
  -got = Byte.run(2n+f, R.DbLearn{}, R.Dzb0{}, (T.reify(U32, t), wn), (T.reify(U32, tab), entry), T.reify(R.Sk, a), keys, n, point, env)
  learned.use(f, source, env, mon, d, s, c, q, i, k, id, p, b, wn, entry, log, a, tab, keys, n, want, below, len, bounds, good, ik, got,
    Learn.refine(f, log, t, a, tab, d, n, keys, i, id, p, b, lenb, prog, cfuel, wb, m, xs, sk, cap, wn, entry, c, w, rd, dep, tableDep, fit, live, state),
    Str.hit.seed(R.dt.hit(step), keys, n, cap, key))

def GoalOn(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db) -> Type:
  @+pos:Skip.Place -> @+id:U32 -> @+p:U32 -> @+words:Words -> @+cache:Str.Cache -> @+want:Bool ->
    Good(f, src, e, mon, d, mode, pos, id, p, words, cache, want) -> Output(src, e, mon, want, Drive.run(f, src, wordsAt(mode, pos, id, p, words), cache, e))

def learn.next(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, below: Goal(f, src, e, mon, d), +fixed: Fixed(src, e, d, limit),
    +pos: Skip.Place, +id: U32, +p: U32, +words: Words, +cache: Str.Cache, +want: Bool,
    good: Good(2n+f, src, e, mon, d, R.DbLearn{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(2n+f, src, wordsAt(R.DbLearn{}, pos, id, p, words), cache, e)):
  Skip.Place{+s, +q, +i, +k} = pos
  match s:
    case SNil{}:
      ((_, (_, ((at, _), (more, _)))), check) = good
      +cur = {Skip.Place{SNil{}, q, i, k} : Skip.Place}
      +actual = U32.is_lt(i, Input.source.len(src))
      Empty.absurd(Output(src, e, mon, want, Drive.run(2n+f, src, wordsAt(R.DbLearn{}, cur, id, p, words), cache, e)),
        B.false_ne_true()(Equal.trans(Bool, False{}, actual, True{},
          Equal.sym(Bool, actual, False{}, Loop.eof.flag(src, q, i, bounds.of(src, e, d, limit, fixed), at)), more)))
    case SCon{Chr{+c}, +tail}:
      learn.cons(f, src, e, mon, d, limit, tail, c, q, i, k, id, p, words, cache, want, below, fixed, good)

def skip.round(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, short: Goal(f, src, e, mon, d), long: Goal(1n+f, src, e, mon, d),
    fixed: Fixed(src, e, d, limit), +pos: Skip.Place, +id: U32, +p: U32, +words: Words, +cache: Str.Cache, +want: Bool,
    good: Good(3n+f, src, e, mon, d, R.DbSkip{}, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(3n+f, src, wordsAt(R.DbSkip{}, pos, id, p, words), cache, e)):
  (bounds, (len, _)) = fixed
  skip.next(f, src, e, mon, d, pos, id, p, words, cache, want, short, long, len, bounds, good)

def small.fuel(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +mode: R.Db, bad: {Nat.is_le(Fuel.overhead(mode), f) == False{} : Bool},
    +pos: Skip.Place, +id: U32, +p: U32, +words: Words, +cache: Str.Cache, +want: Bool,
    good: Good(f, src, e, mon, d, mode, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(f, src, wordsAt(mode, pos, id, p, words), cache, e)):
  ((_, (_, (_, (_, (_, (_, (_, budget))))))), check) = good
  +phase = Fuel.overhead(mode)
  +m = Resume.remaining(src, pos)
  have = N.le_trans(phase, Fuel.cost(m, phase), f, N.le_add_left(phase, Fuel.base(m)), budget)
  Empty.absurd(Output(src, e, mon, want, Drive.run(f, src, wordsAt(mode, pos, id, p, words), cache, e)),
    B.true_ne_false()(Equal.trans(Bool, True{}, Nat.is_le(phase, f), False{}, Equal.sym(Bool, Nat.is_le(phase, f), True{}, have), bad)))

def step(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, below: Goal(f, src, e, mon, d),
    learn: GoalOn(1n+f, src, e, mon, d, R.DbLearn{}), skip: GoalOn(1n+f, src, e, mon, d, R.DbSkip{}), +fixed: Fixed(src, e, d, limit),
    +mode: R.Db, +pos: Skip.Place, +id: U32, +p: U32, +words: Words, +cache: Str.Cache, +want: Bool,
    good: Good(1n+f, src, e, mon, d, mode, pos, id, p, words, cache, want)) ->
    Output(src, e, mon, want, Drive.run(1n+f, src, wordsAt(mode, pos, id, p, words), cache, e)):
  match mode:
    case R.DbPrime{}:
      prime.next(f, src, e, mon, d, pos, id, p, words, cache, want, below, good)
    case R.DbRead{}:
      read.next(f, src, e, mon, d, limit, pos, id, p, words, cache, want, below, fixed, good)
    case R.DbLearn{}:
      learn(pos, id, p, words, cache, want, good)
    case R.DbSkip{}:
      skip(pos, id, p, words, cache, want, good)
    case R.DbEnd{}:
      end.next(f, src, e, mon, d, pos, id, p, words, cache, want, bounds.of(src, e, d, limit, fixed), good)
    case R.DbFull{}:
      full.next(f, src, e, mon, d, pos, id, p, words, cache, want, good)
    case R.DbHit{}:
      ((_, (_, (_, (impossible, _)))), check) = good
      match impossible:
    case R.DbSkipped{}:
      ((_, (_, (_, (impossible, _)))), check) = good
      match impossible:
    case R.DbKind{}:
      ((_, (_, (_, (impossible, _)))), check) = good
      match impossible:
    case R.DbTake{}:
      ((_, (_, (_, (impossible, _)))), check) = good
      match impossible:

# Every callback is at the exact smaller fuel of its real packed continuation.
def checked(+f: Nat, +src: Input.Source, +e: Byte.Env, +mon: Monitor.Watch<Shift.scan.env(e)>, +d: Nat, +limit: Nat, +fixed: Fixed(src, e, d, limit)) -> Goal(f, src, e, mon, d):
  match f:
    case 0n:
      exhausted(src, e, mon, d)
    case 1n:
      step(0n, src, e, mon, d, limit, checked(0n, src, e, mon, d, limit, fixed),
        small.fuel(1n, src, e, mon, d, R.DbLearn{}, {==}), small.fuel(1n, src, e, mon, d, R.DbSkip{}, {==}), fixed)
    case 2n:
      step(1n, src, e, mon, d, limit, checked(1n, src, e, mon, d, limit, fixed),
        learn.next(0n, src, e, mon, d, limit, checked(0n, src, e, mon, d, limit, fixed), fixed),
        small.fuel(2n, src, e, mon, d, R.DbSkip{}, {==}), fixed)
    case 3n+ +g:
      step(2n+g, src, e, mon, d, limit, checked(2n+g, src, e, mon, d, limit, fixed),
        learn.next(1n+g, src, e, mon, d, limit, checked(1n+g, src, e, mon, d, limit, fixed), fixed),
        skip.round(g, src, e, mon, d, limit, checked(g, src, e, mon, d, limit, fixed), checked(1n+g, src, e, mon, d, limit, fixed), fixed), fixed)

def unwatch(+src: Input.Source, +e: Byte.Env, +want: Bool, -r: Array<U32> & R.Dr, out: Output(src, e, Monitor.BoolOnly{}, want, r)) ->
    Loop.Output(src, e, want, r):
  (got, (eq, (verdict, _))) = out
  (got, (eq, verdict))
