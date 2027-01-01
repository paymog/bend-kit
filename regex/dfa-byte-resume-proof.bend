import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./dfa-byte-fuel-proof.bend as Fuel
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-learn-proof.bend as Learn
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-skip-proof.bend as Skip
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ./dfa-skip-round-proof.bend as Row

type Resume is Data:
  Resume{fuel: Nat, mode: R.Db, place: Skip.Place, restart: U32}

def place(next: Resume) -> Skip.Place:
  Resume{_, _, pos, _} = next
  pos

def saved(next: Resume) -> U32:
  Resume{_, _, _, p} = next
  p

def run(next: Resume, +src: Input.Source, env: Byte.Env, b: U32,
    rt: Array<U32> & U32, sts: Array<R.Sk>, keys: R.Trie<List<&2, R.Ix>>, n: U32) -> Array<U32> & R.Dr:
  Resume{fuel, mode, Skip.Place{_, _, +i, id}, p} = next
  Byte.run(fuel, mode, R.Dzb0{}, Array.get(U32, Skip.buffer(src), (i >> 2n : U32)), rt, sts, keys, n, Byte.Pos{i, id, p, b}, env)

def Good(+src: Input.Source, +env: Byte.Env, next: Resume, +want: Bool) -> Data:
  Resume{+f, +mode, +pos, +p} = next
  +Sigma<Skip.PlaceOK(src, Shift.scan.env(env), pos), _ =>
    +Sigma<{Skip.answer(Shift.scan.env(env), pos) == want : Bool}, _ =>
      +Sigma<Loop.Saved(src, env, p, want), _ => N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), Skip.index(pos)), Fuel.overhead(mode)), f)>>>

def FuelAt(+f: Nat, next: Resume) -> Data:
  Resume{+g, _, _, _} = next
  +Sigma<Bool, still => {g == Bool.pick(Nat, still, 1n+f, f) : Nat}>

def ready.mode(more: Bool) -> R.Db:
  Bool.pick(R.Db, more, R.DbPrime{}, R.DbEnd{})

def Phase(+env: Byte.Env, next: Resume) -> Data:
  Resume{_, +mode, +pos, _} = next
  +Sigma<N.lt(U32.to_nat(Skip.kind(pos)), 3n), _ => {mode == ready.mode(U32.is_lt(Skip.index(pos), Learn.length(env))) : R.Db}>

def restart(m: Skip.Motion, +pos: Skip.Place, +p: U32) -> U32:
  match m:
    case Skip.Still{}:
      p
    case Skip.Crossed{_}:
      Skip.index(pos)

def Progress(+src: Input.Source, +env: Byte.Env, +from: Skip.Place, +old: U32, next: Resume) -> Data:
  Resume{_, _, +pos, +p} = next
  +Sigma<Skip.Motion, m => +Sigma<Skip.Witness(m, src, Shift.scan.env(env), from, pos), _ =>
    {p == restart(m, pos, old) : U32}>>

def ResultAt(+f: Nat, +src: Input.Source, +env: Byte.Env, +from: Skip.Place, +p: U32, +want: Bool, +b: U32, -rt: Array<U32> & U32, -sts: Array<R.Sk>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, -got: Array<U32> & R.Dr) -> Type:
  (&next: Resume -> Good(src, env, next, want) & Phase(env, next) & FuelAt(f, next) & Progress(src, env, from, p, next) &
    {got == run(next, src, env, b, rt, sts, keys, n) : Array<U32> & R.Dr})

def ready.cost(more: Bool) -> N.le(Fuel.overhead(ready.mode(more)), 4n):
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def remaining(+src: Input.Source, pos: Skip.Place) -> Nat:
  Fuel.remaining(Input.source.len(src), Skip.index(pos))

def text(pos: Skip.Place) -> String:
  Skip.Place{s, _, _, _} = pos
  s

def scalar(pos: Skip.Place) -> U32:
  Skip.Place{_, q, _, _} = pos
  q

def within(+src: Input.Source, pos: Skip.Place, bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), text(pos), scalar(pos), Skip.index(pos))) ->
    N.le(U32.to_nat(Skip.index(pos)), U32.to_nat(Input.source.len(src))):
  Input.Source{+whole, +len, +limit} = src
  Skip.Place{s, q, i, _} = pos
  (fit, (bytes, (_, (size, _)))) = bounds
  Input.within(whole, s, len, q, i, limit, fit, bytes, size, at)

def stay.budget(+n: Nat, +f: Nat, have: N.le(Fuel.cost(n, 6n), 3n+f)) -> N.le(Fuel.cost(n, 4n), 1n+f):
  Fuel.stay(n, 5n, 4n, 1n+f, {==}, Fuel.stay(n, 6n, 5n, 2n+f, {==}, have))

def move.budget(+src: Input.Source, +i: U32, +j: U32, +f: Nat, +more: Bool,
    strict: N.lt(U32.to_nat(i), U32.to_nat(j)), last: N.le(U32.to_nat(j), U32.to_nat(Input.source.len(src))),
    have: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), i), 6n), 3n+f)) ->
    N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), j), Fuel.overhead(ready.mode(more))), f):
  +len = Input.source.len(src)
  +old = Fuel.remaining(len, i)
  +new = Fuel.remaining(len, j)
  +next = Fuel.overhead(ready.mode(more))
  +scanned = Fuel.stay(old, 6n, 5n, 2n+f, {==}, have)
  +smaller = Fuel.remaining.shrinks(U32.to_nat(len), U32.to_nat(i), U32.to_nat(j), strict, last)
  +moved = Fuel.move(new, old, 4n, 5n, 1n+f, smaller, {==}, scanned)
  Fuel.stay(new, 5n, next, f, N.succ_le_succ(next, 4n, ready.cost(more)), moved)

def still(+f: Nat, +src: Input.Source, +e: Byte.Env, pos: Skip.Place, +p: U32, +b: U32, +want: Bool,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    ok: Skip.PlaceOK(src, Shift.scan.env(e), pos), answer: {Skip.answer(Shift.scan.env(e), pos) == want : Bool},
    saved: Loop.Saved(src, e, p, want), budget: N.le(Fuel.cost(remaining(src, pos), 6n), 3n+f), phase: Phase(e, Resume{1n+f, R.DbPrime{}, pos, p})) ->
    ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n,
      Shift.skipped.next(1n+f, U32.is_ne(Skip.index(pos), Skip.index(pos)), Skip.buffer(src), Skip.index(pos),
        rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e)):
  Skip.Place{+s, +q, +i, +k} = pos
  +next = {Resume{1n+f, R.DbPrime{}, Skip.Place{s, q, i, k}, p} : Resume}
  (next, ((ok, (answer, (saved, stay.budget(Fuel.remaining(Input.source.len(src), i), f, budget)))),
    (phase, ((True{}, {==}), ((Skip.Still{}, ({==}, {==})), Shift.resume.still(1n+f, i, k, p, b, e, Skip.buffer(src), rt, sts, keys, n))))))

def moved(+f: Nat, +src: Input.Source, env: Byte.Env, +from: Skip.Place, +p: U32, +b: U32, +s: String, +q: U32, +j: U32,
    +last: U32, +k: U32, +want: Bool, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +bounds: Input.Bound(src), ok: Skip.PlaceOK(src, Shift.scan.env(env), Skip.Place{s, q, j, k}),
    +answer: {Skip.answer(Shift.scan.env(env), Skip.Place{s, q, j, k}) == want : Bool},
    +at: Idle.Position(Input.source.whole(src), s, q, j, last),
    +same: {k == R.dk.of(Skip.word.boundaries(Shift.scan.env(env)), last) : U32},
    +strict: N.lt(U32.to_nat(Skip.index(from)), U32.to_nat(j)),
    path: Skip.DeadPath<Shift.scan.env(env), from, Skip.Place{s, q, j, k}>,
    budget: N.le(Fuel.cost(Fuel.remaining(Input.source.len(src), Skip.index(from)), 6n), 3n+f)) ->
    ResultAt(f, src, env, from, p, want, b, rt, sts, keys, n,
      Shift.skipped.next(1n+f, U32.is_ne(j, Skip.index(from)), Skip.buffer(src), j, rt, sts, keys, n, Byte.Pos{Skip.index(from), Skip.kind(from), p, b}, env)):
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +len} = env
  +ee = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, len} : Byte.Env}
  +engine = {Skip.Engine{prog, fuel, wb, m, sets} : Skip.Engine}
  +pos = {Skip.Place{s, q, j, k} : Skip.Place}
  +more = U32.is_lt(j, len)
  +next = {Resume{f, ready.mode(more), pos, j} : Resume}
  +actual = R.dk.of(wb, last)
  +i = Skip.index(from)
  +id = Skip.kind(from)
  -a = Skip.buffer(src)
  -got = Shift.skipped.next(1n+f, U32.is_ne(j, i), a, j, rt, sts, keys, n, Byte.Pos{i, id, p, b}, ee)
  +residual : {Skip.verdict(s, actual, engine) == want : Bool} = (
    %same : {Skip.verdict(s, _, engine) == want : Bool}
    answer)
  +retry = Loop.save.after(src, ee, s, q, j, last, want, at, residual)
  left = within(src, pos, bounds, Input.at.idle(Input.source.whole(src), s, q, j, last, at))
  preserve : {got == run(next, src, ee, b, rt, sts, keys, n) : Array<U32> & R.Dr} = (
    %Equal.sym(U32, k, actual, same) :
      {got == run(Resume{f, ready.mode(more), Skip.Place{s, q, j, _}, j}, src, ee, b, rt, sts, keys, n) : Array<U32> & R.Dr}
    Shift.resume.moved(f, src, ee, s, q, i, j, last, id, p, b, rt, sts, keys, n, bounds, at, strict))
  small : N.lt(U32.to_nat(k), 3n) = (
    %Equal.sym(U32, k, actual, same) : N.lt(U32.to_nat(_), 3n)
    Row.small.kind(wb && R.is_word(last)))
  (next, ((ok, (answer, (retry, move.budget(src, i, j, f, more, strict, left, budget)))),
    ((small, {==}), ((False{}, {==}), ((Skip.Crossed{last}, ((strict, (at, (same, path))), {==})), preserve)))))

def case.of(motion: Skip.Motion, +f: Nat, +src: Input.Source, +e: Byte.Env, +pos: Skip.Place, dst: Skip.Place,
    +p: U32, +b: U32, +want: Bool, -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    +bounds: Input.Bound(src), old: Skip.PlaceOK(src, Shift.scan.env(e), pos), fresh: Skip.PlaceOK(src, Shift.scan.env(e), dst),
    before: {Skip.answer(Shift.scan.env(e), pos) == want : Bool},
    advanced: {Skip.answer(Shift.scan.env(e), pos) == Skip.answer(Shift.scan.env(e), dst) : Bool},
    how: Skip.Witness(motion, src, Shift.scan.env(e), pos, dst), saved: Loop.Saved(src, e, p, want),
    budget: N.le(Fuel.cost(remaining(src, pos), 6n), 3n+f), phase: Phase(e, Resume{1n+f, R.DbPrime{}, pos, p})) ->
    ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n,
      Shift.skipped.next(1n+f, U32.is_ne(Skip.index(dst), Skip.index(pos)), Skip.buffer(src), Skip.index(dst),
        rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e)):
  match motion:
    case Skip.Still{}:
      %how : ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n,
        Shift.skipped.next(1n+f, U32.is_ne(Skip.index(_), Skip.index(pos)), Skip.buffer(src), Skip.index(_),
          rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e))
      still(f, src, e, pos, p, b, want, rt, sts, keys, n, old, before, saved, budget, phase)
    case Skip.Crossed{+last}:
      Skip.Place{+s, +q, +j, +k} = dst
      (strict, (at, (same, path))) = how
      +now = {Skip.Place{s, q, j, k} : Skip.Place}
      +engine = Shift.scan.env(e)
      answer = Equal.trans(Bool, Skip.answer(engine, now), Skip.answer(engine, pos), want,
        Equal.sym(Bool, Skip.answer(engine, pos), Skip.answer(engine, now), advanced), before)
      moved(f, src, e, pos, p, b, s, q, j, last, k, want, rt, sts, keys, n, bounds, fresh, answer, at, same, strict, path, budget)

def use(+f: Nat, +src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +p: U32, +b: U32, +want: Bool,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, -got: Array<U32> & R.Dr,
    bounds: Input.Bound(src), old: Skip.PlaceOK(src, Shift.scan.env(e), pos),
    before: {Skip.answer(Shift.scan.env(e), pos) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    budget: N.le(Fuel.cost(remaining(src, pos), 6n), 3n+f), phase: Phase(e, Resume{1n+f, R.DbPrime{}, pos, p}),
    shifted: Shift.Shifted(1n+f, src, e, pos, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, rt, sts, keys, n, got)) ->
    ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n, got):
  (+dst, (fresh, (ans, ((motion, how), eq)))) = shifted
  -res = Shift.skipped.next(1n+f, U32.is_ne(Skip.index(dst), Skip.index(pos)), Skip.buffer(src), Skip.index(dst),
    rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e)
  %Equal.sym(Array<U32> & R.Dr, got, res, eq) : ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n, _)
  case.of(motion, f, src, e, pos, dst, p, b, want, rt, sts, keys, n, bounds, old, fresh, before, ans, how, saved, budget, phase)

# Arbitrarily many ASCII and wide skips, followed by the actual mode selection,
# preserve the packed buffer and the DFA result at the retained restart.
def resume(+f: Nat, +src: Input.Source, +e: Byte.Env, +pos: Skip.Place, +p: U32, +b: U32, +wn: U32, +want: Bool,
    -rt: Array<U32> & U32, -sts: Array<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32,
    len: {Learn.length(e) == Input.source.len(src) : U32}, +bounds: Input.Bound(src), +old: Skip.PlaceOK(src, Shift.scan.env(e), pos),
    before: {Skip.answer(Shift.scan.env(e), pos) == want : Bool}, saved: Loop.Saved(src, e, p, want),
    budget: N.le(Fuel.cost(remaining(src, pos), 6n), 3n+f), phase: Phase(e, Resume{1n+f, R.DbPrime{}, pos, p})) ->
    ResultAt(f, src, e, pos, p, want, b, rt, sts, keys, n,
      Shift.skip.run(2n+f, (Skip.buffer(src), wn), rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e)):
  -got = Shift.skip.run(2n+f, (Skip.buffer(src), wn), rt, sts, keys, n, Byte.Pos{Skip.index(pos), Skip.kind(pos), p, b}, e)
  use(f, src, e, pos, p, b, want, rt, sts, keys, n, got, bounds, old, before, saved, budget, phase,
    Shift.shift(1n+f, src, e, pos, Skip.kind(pos), p, b, wn, rt, sts, keys, n, len, bounds, old))
