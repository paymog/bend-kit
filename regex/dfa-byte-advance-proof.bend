import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-position-proof.bend as Position
import ./dfa-byte-fuel-proof.bend as Fuel
import ./dfa-byte-idle-round-proof.bend as Shift
import ./dfa-byte-loop-proof.bend as Loop
import ./dfa-byte-read-proof.bend as Byte
import ./dfa-byte-resume-proof.bend as Resume
import ./dfa-byte-skip-proof.bend as Skip
import ./dfa-idle-proof.bend as Rows
import ./dfa-learn-proof.bend as Key
import ./dfa-restart-proof.bend as Restart
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

def enabled(e: Byte.Env) -> Bool:
  Byte.Env{_, _, _, _, _, sk, _, _} = e
  sk

def Guarded(flag: Bool, +s: String, +k: U32, +e: Skip.Engine) -> Data:
  match flag:
    case False{}:
      Unit
    case True{}:
      Skip.safe(s, k, e)

# The DFA can only enter DbSkip when its lead table is enabled. Other
# rounds need scalar coordinates but no assertion about a disabled table.
def PlaceOK(+src: Input.Source, +e: Byte.Env, pos: Skip.Place) -> Data:
  Skip.Place{+s, +q, +i, +k} = pos
  +Sigma<Input.At(Input.source.whole(src), s, q, i), _ =>
    +Sigma<S.scalars(s), _ => Guarded(enabled(e), s, k, Shift.scan.env(e))>>

def required(flag: Bool, +s: String, +k: U32, +e: Skip.Engine, on: {flag == True{} : Bool},
    safety: Guarded(flag, s, k, e)) -> Skip.safe(s, k, e):
  match flag:
    case False{}:
      Empty.absurd(Skip.safe(s, k, e), B.false_ne_true()(on))
    case True{}:
      safety

def require.scan(+src: Input.Source, +e: Byte.Env, pos: Skip.Place, on: {enabled(e) == True{} : Bool},
    ok: PlaceOK(src, e, pos)) -> Skip.PlaceOK(src, Shift.scan.env(e), pos):
  Skip.Place{+s, +q, +i, +k} = pos
  (at, (valid, safety)) = ok
  (at, (valid, required(enabled(e), s, k, Shift.scan.env(e), on, safety)))

def optional(flag: Bool, +s: String, +k: U32, +e: Skip.Engine, safety: Skip.safe(s, k, e)) -> Guarded(flag, s, k, e):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      safety

def after.scan(+src: Input.Source, +e: Byte.Env, pos: Skip.Place, ok: Skip.PlaceOK(src, Shift.scan.env(e), pos)) -> PlaceOK(src, e, pos):
  Skip.Place{+s, +q, +i, +k} = pos
  (at, (valid, safety)) = ok
  (at, (valid, optional(enabled(e), s, k, Shift.scan.env(e), safety)))

def after.scalar(flag: Bool, +s: String, +c: U32, +k: U32, e: Skip.Engine, old: Guarded(flag, SCon{Chr{c}, s}, k, e)) ->
    Guarded(flag, s, R.dk.of(Skip.word.boundaries(e), c), e):
  match flag:
    case False{}:
      Unit{}
    case True{}:
      Skip.Engine{_, _, _, _, _} = e
      (_, tail) = old
      tail

# Prime, read, and learn require an actual scalar. Skip additionally requires
# the canonical idle row for the preceding scalar. End reads only the row.
def More(+src: Input.Source, +pos: Skip.Place, +flag: Bool) -> Data:
  {U32.is_lt(Skip.index(pos), Input.source.len(src)) == flag : Bool}

def Active(mode: R.Db, +src: Input.Source, +pos: Skip.Place, +id: U32, +on: Bool) -> Data:
  match mode:
    case R.DbPrime{}:
      More(src, pos, True{})
    case R.DbRead{}:
      More(src, pos, True{})
    case R.DbLearn{}:
      More(src, pos, True{})
    case R.DbSkip{}:
      +Sigma<More(src, pos, True{}), _ => +Sigma<N.lt(U32.to_nat(id), 3n), _ =>
        +Sigma<{id == Resume.kind(pos) : U32}, _ => {on == True{} : Bool}>>>
    case R.DbEnd{}:
      More(src, pos, False{})
    case R.DbFull{}:
      Unit
    case _:
      Empty

def more(+src: Input.Source, pos: Skip.Place, bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), Resume.text(pos), Resume.scalar(pos), Skip.index(pos))) ->
    {U32.is_lt(Skip.index(pos), Input.source.len(src)) == Bool.not(String.is_empty(Resume.text(pos))) : Bool}:
  Skip.Place{+s, +q, +i, _} = pos
  match s:
    case SNil{}:
      Loop.eof.flag(src, q, i, bounds, at)
    case SCon{Chr{+c}, +tail}:
      Loop.next.flag(src, c, tail, q, i, bounds, at)

def limit(mode: R.Db) -> N.le(Fuel.overhead(mode), 6n):
  match mode:
    case R.DbSkip{}:
      {==}
    case R.DbSkipped{}:
      {==}
    case R.DbKind{}:
      {==}
    case R.DbPrime{}:
      {==}
    case R.DbRead{}:
      {==}
    case R.DbLearn{}:
      {==}
    case R.DbTake{}:
      {==}
    case R.DbEnd{}:
      {==}
    case R.DbHit{}:
      {==}
    case R.DbFull{}:
      {==}

def budget(+old: Nat, +new: Nat, +phase: Nat, +mode: R.Db, +f: Nat, crossed: N.le(1n+new, old),
    before: N.le(Fuel.cost(old, 1n+phase), 1n+f)) -> N.le(Fuel.cost(new, Fuel.overhead(mode)), f):
  Fuel.move(new, old, phase, Fuel.overhead(mode), f, crossed, limit(mode), before)

def choose(is.skip: Bool, flag: Bool, +ready: R.Db, +src: Input.Source, +pos: Skip.Place, +id: U32, +on: Bool,
    can: Active(ready, src, pos, id, on), has: More(src, pos, True{}),
    +idle: {U32.is_le(id, 2) == flag : Bool}, kind: {U32.is_le(id, 2) == True{} : Bool} -> {id == Resume.kind(pos) : U32},
    allow: {is.skip == True{} : Bool} -> {on == True{} : Bool}) ->
    Active(Bool.pick(R.Db, is.skip && flag, R.DbSkip{}, ready), src, pos, id, on):
  match is.skip flag:
    case True{} True{}:
      (has, (Restart.small(id, idle), (kind(idle), allow({==}))))
    case True{} False{}:
      can
    case False{} _:
      can

def mode.more(m: Bool, +src: Input.Source, +pos: Skip.Place, +id: U32, +sk: Bool, +ready: R.Db, +on: Bool,
    +eq: More(src, pos, m), can: More(src, pos, True{}) -> Active(ready, src, pos, id, on),
    idle: {U32.is_le(id, 2) == True{} : Bool} -> {id == Resume.kind(pos) : U32},
    allow: {sk == True{} : Bool} -> {on == True{} : Bool}) ->
    Active(Bool.pick(R.Db, m, Bool.pick(R.Db, sk && U32.is_le(id, 2), R.DbSkip{}, ready), R.DbEnd{}), src, pos, id, on):
  match m:
    case False{}:
      eq
    case True{}:
      choose(sk, U32.is_le(id, 2), ready, src, pos, id, on, can(eq), eq, {==}, idle, allow)

def mode.full(full: Bool, +src: Input.Source, +pos: Skip.Place, +id: U32, +sk: Bool, +ready: R.Db, +on: Bool,
    can: More(src, pos, True{}) -> Active(ready, src, pos, id, on),
    idle: {U32.is_le(id, 2) == True{} : Bool} -> {id == Resume.kind(pos) : U32},
    allow: {sk == True{} : Bool} -> {on == True{} : Bool}) ->
    Active(Bool.pick(R.Db, full, R.DbFull{}, Bool.pick(R.Db, U32.is_lt(Skip.index(pos), Input.source.len(src)),
      Bool.pick(R.Db, sk && U32.is_le(id, 2), R.DbSkip{}, ready), R.DbEnd{})), src, pos, id, on):
  match full:
    case True{}:
      Unit{}
    case False{}:
      mode.more(U32.is_lt(Skip.index(pos), Input.source.len(src)), src, pos, id, sk, ready, on, {==}, can, idle, allow)

def mode(+src: Input.Source, +pos: Skip.Place, +id: U32, +sk: Bool, +ready: R.Db, +on: Bool,
    can: More(src, pos, True{}) -> Active(ready, src, pos, id, on),
    idle: {U32.is_le(id, 2) == True{} : Bool} -> {id == Resume.kind(pos) : U32},
    allow: {sk == True{} : Bool} -> {on == True{} : Bool}) ->
    Active(R.dfa.mode(id, Skip.index(pos), Input.source.len(src), sk, ready), src, pos, id, on):
  mode.full(U32.is_eq(id, R.seed.id()), src, pos, id, sk, ready, on, can, idle, allow)

def destination(+s: String, +c: U32, +q: U32, +i: U32, +e: Byte.Env) -> Skip.Place:
  Skip.Place{s, (q + 1 : U32), (i + R.u8w(c) : U32), R.dk.of(Shift.word.boundaries(e), c)}

def Next(+src: Input.Source, +e: Byte.Env, +s: String, +c: U32, +q: U32, +i: U32) -> Data:
  +dst = destination(s, c, q, i, e)
  +Sigma<PlaceOK(src, e, dst), _ =>
    +Sigma<Idle.Position(Input.source.whole(src), s, Resume.scalar(dst), Skip.index(dst), c), _ =>
      N.le(1n+Resume.remaining(src, dst), Fuel.remaining(Input.source.len(src), i))>>

# Coordinate progression is the same for a cached ASCII step and a newly
# learned scalar. The guard for the suffix is already in the old cursor.
def advance(+src: Input.Source, e: Byte.Env, +s: String, +c: U32, +q: U32, +i: U32, +k: U32,
    +bounds: Input.Bound(src), old: PlaceOK(src, e, Skip.Place{SCon{Chr{c}, s}, q, i, k})) ->
    Next(src, e, s, c, q, i):
  Input.Source{+whole, +len, +lim} = src
  Byte.Env{+prog, +fuel, +wb, +m, +sets, +sk, +cap, +lenb} = e
  (+fit, (+size, (+code, _))) = bounds
  (+at, ((_, valid), safe)) = old
  +src0 = {Input.Source{whole, len, lim} : Input.Source}
  +env = {Byte.Env{prog, fuel, wb, m, sets, sk, cap, lenb} : Byte.Env}
  +dst = destination(s, c, q, i, env)
  +j = Skip.index(dst)
  +here = Input.advance(whole, c, s, q, i, lim, fit, size, code, at)
  +next = Input.at.idle(whole, s, Resume.scalar(dst), j, c, here)
  +bound = Resume.within(src0, dst, bounds, next)
  +strict = Position.step.strict(src0, c, s, q, i, bounds, at)
  ((next, (valid, after.scalar(sk, s, c, k, Shift.scan.env(env), safe))),
    (here, Fuel.remaining.shrinks(U32.to_nat(len), U32.to_nat(i), U32.to_nat(j), strict, bound)))

def idle.key(+e: Byte.Env, +states: T.Tree<R.Sk>, +s: String, +c: U32, +q: U32, +i: U32, +id: U32, +step: R.Dt,
    rows: Rows.Rows(states), key: {T.read(R.Sk, states, id) == Key.target(step, Shift.word.boundaries(e), c) : R.Sk},
    idle: {U32.is_le(id, 2) == True{} : Bool}) -> {id == Resume.kind(destination(s, c, q, i, e)) : U32}:
  Restart.at.idle(states, id, step, Shift.word.boundaries(e), c, rows, Restart.small(id, idle), key)
