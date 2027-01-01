import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-position-proof.bend as Position
import ./byte-pike-skip-proof.bend as PikeSkip
import ./byte-skip-cursor-proof.bend as Cursor
import ./utf8-aligned-proof.bend as Align
import ./byte-skip-proof.bend as Raw
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ./dfa-skip-proof.bend as Skip
import ../bytes/append-proof.bend as Packed
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import ../encoding/encoding.bend as E
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Arith
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scalar.fit.at(+c: U32, +lim: U32, +n: Nat, eq: {U32.to_nat(lim) == n : Nat},
    valid: S.scalar(c), small: {U32.is_lt(1114111, lim) == True{} : Bool}) -> N.lt(U32.to_nat(c), n):
  (top, _) = valid
  %eq : N.lt(U32.to_nat(c), _)
  Arith.lt.nat(c, lim, Arith.le.under(c, 1114111, lim, top, small))

def scalar.fit(+c: U32, valid: S.scalar(c)) -> N.lt(U32.to_nat(c), L.pow2(24n)):
  scalar.fit.at(c, U32.shln(1, 24n), L.pow2(24n), F.shln_one_nat(24n, {==}), valid, {==})

def Width(+w: U32) -> Data:
  +Sigma<{U32.is_eq(w, 0) == False{} : Bool}, _ => N.lt(U32.to_nat(w), L.pow2(8n))>

def width(ascii: Bool, small: Bool, medium: Bool) ->
    Width(Bool.pick(U32, ascii, 1, Bool.pick(U32, small, 2, Bool.pick(U32, medium, 3, 4)))):
  match ascii small medium:
    case True{} _ _:
      ({==}, {==})
    case False{} True{} _:
      ({==}, {==})
    case False{} False{} True{}:
      ({==}, {==})
    case False{} False{} False{}:
      ({==}, {==})

def width.scalar(+c: U32) -> Width(R.u8w(c)):
  width(U32.is_lt(c, 128), U32.is_lt(c, 2048), U32.is_lt(c, 65536))

def shr.zero(+v: U32, +k: Nat, +n: Nat, same: {n == L.pow2(k) : Nat},
    pos: N.lt(0n, n), fit: N.lt(U32.to_nat(v), n)) -> {U32.shrn(v, k) == 0 : U32}:
  +x = U32.to_nat(v)
  +sum : {Nat.add(Nat.mul(0n, n), x) == x : Nat} = (%Equal.sym(Nat, Nat.mul(0n, n), 0n, N.zero_mul(n)) : {Nat.add(_, x) == x : Nat}; {==})
  +q = L.div_unique(n, 0n, x, x, pos, fit, sum)
  +div : {Nat.div(x, L.pow2(k)) == 0n : Nat} = (%same : {Nat.div(x, _) == 0n : Nat}; Equal.sym(Nat, 0n, Nat.div(x, n), q))
  L.u32_to_nat_inj(U32.shrn(v, k), 0, Equal.trans(Nat, U32.to_nat(U32.shrn(v, k)), Nat.div(x, L.pow2(k)), 0n, F.shrn_nat(v, k), div))

def upper(+w: U32, fit: N.lt(U32.to_nat(w), L.pow2(8n))) -> {U32.shrn(U32.shln(w, 24n), 24n) == w : U32}:
  %Equal.sym(U32, U32.shrn(U32.shln(w, 24n), 24n), U32.and(w, 255), F.high_field(8, w, {==})) : {_ == w : U32}
  F.and_mask_small(w, 8, {==}, fit)

def pack.width(+c: U32, +w: U32, code: N.lt(U32.to_nat(c), L.pow2(24n)), small: N.lt(U32.to_nat(w), L.pow2(8n))) ->
    {U32.shrn(R.dc.pack(R.Dc{c, w}), 24n) == w : U32}:
  +hi = U32.shln(w, 24n)
  +v = U32.or(hi, c)
  %Equal.sym(U32, U32.shrn(v, 24n), U32.or(U32.shrn(hi, 24n), U32.shrn(c, 24n)), F.shrn_or(24n, hi, c)) : {_ == w : U32}
  %Equal.sym(U32, U32.shrn(hi, 24n), w, upper(w, small)) : {U32.or(_, U32.shrn(c, 24n)) == w : U32}
  %Equal.sym(U32, U32.shrn(c, 24n), 0, shr.zero(c, 24n, L.pow2(24n), {==}, F.pow2_pos(24n), code)) : {U32.or(w, _) == w : U32}
  %F.u32_or_comm(0, w) : {_ == w : U32}
  F.u32_zero_or(w)

def pack.mask(+c: U32, +w: U32, +mask: U32, +eq: {Bits.mask(24) == mask : U32}) ->
    {U32.and(R.dc.pack(R.Dc{c, w}), mask) == U32.and(c, mask) : U32}:
  +hi = U32.shln(w, 24n)
  +v = U32.or(c, hi)
  %eq : {U32.and(R.dc.pack(R.Dc{c, w}), _) == U32.and(c, _) : U32}
  +mask = Bits.mask(24)
  %Equal.sym(U32, U32.or(hi, c), v, F.u32_or_comm(hi, c)) : {U32.and(_, mask) == U32.and(c, mask) : U32}
  %Equal.sym(U32, U32.and(v, mask), U32{F.low(32n, 24n, F.word(v))}, F.and_mask_word(v, 24)) : {_ == U32.and(c, mask) : U32}
  %Equal.sym(U32, U32.and(c, mask), U32{F.low(32n, 24n, F.word(c))}, F.and_mask_word(c, 24)) : {U32{F.low(32n, 24n, F.word(v))} == _ : U32}
  %Equal.sym(Word(32n), F.word(v), Word.or(32n, F.word(c), F.word(hi)), F.word_or(c, hi)) :
    {U32{F.low(32n, 24n, _)} == U32{F.low(32n, 24n, F.word(c))} : U32}
  %Equal.sym(Word(32n), F.word(hi), F.wshl(24n, 32n, F.word(w)), F.word_shln(24n, w)) :
    {U32{F.low(32n, 24n, Word.or(32n, F.word(c), _))} == U32{F.low(32n, 24n, F.word(c))} : U32}
  Equal.cong(Word(32n), U32, x => U32{x},
    F.low(32n, 24n, Word.or(32n, F.word(c), F.wshl(24n, 32n, F.word(w)))), F.low(32n, 24n, F.word(c)),
    F.low_or_shift(32n, 24n, 24n, F.word(c), F.word(w), {==}))

def mask.exact(+c: U32, +n: U32, +mask: U32, +k: Nat, bits: {U32.to_nat(n) == k : Nat},
    eq: {Bits.mask(n) == mask : U32}, within: N.le(U32.to_nat(n), 32n), fit: N.lt(U32.to_nat(c), L.pow2(k))) ->
    {U32.and(c, mask) == c : U32}:
  %eq : {U32.and(c, _) == c : U32}
  low : N.lt(U32.to_nat(c), L.pow2(U32.to_nat(n))) = (
    %Equal.sym(Nat, U32.to_nat(n), k, bits) : N.lt(U32.to_nat(c), L.pow2(_))
    fit)
  F.and_mask_small(c, n, within, low)

def pack.code.at(+c: U32, +w: U32, +mask: U32, +eq: {Bits.mask(24) == mask : U32}, fit: N.lt(U32.to_nat(c), L.pow2(24n))) ->
    {U32.and(R.dc.pack(R.Dc{c, w}), mask) == c : U32}:
  Equal.trans(U32, U32.and(R.dc.pack(R.Dc{c, w}), mask), U32.and(c, mask), c,
    pack.mask(c, w, mask, eq), mask.exact(c, 24, mask, 24n, {==}, eq, {==}, fit))

def pack.code(+c: U32, +w: U32, fit: N.lt(U32.to_nat(c), L.pow2(24n))) ->
    {U32.and(R.dc.pack(R.Dc{c, w}), 16777215) == c : U32}:
  pack.code.at(c, w, 16777215, {==}, fit)

type Engine is Data:
  Engine{prog: R.Trie<R.Inst>, fuel: Nat, wb: Bool, table: R.Asc, sets: List<&2, R.Inst>}

def table(e: Engine) -> R.Asc:
  Engine{_, _, _, m, _} = e
  m

def safe(+s: String, +k: U32, e: Engine) -> Data:
  Engine{prog, fuel, wb, m, sets} = e
  Skip.SafeScan(s, k, m, sets, prog, fuel, wb)

def verdict(+s: String, +k: U32, e: Engine) -> Bool:
  Engine{prog, fuel, wb, _, _} = e
  Trace.trace(s, R.dk.key(k, Nil{}), prog, fuel, wb)

def crossed.kind(+n: Nat, +s: String, +k: U32, e: Engine) -> U32:
  Engine{_, _, wb, _, _} = e
  Skip.next.kind(n, s, k, wb)

def Dead(+c: U32, +k: U32, e: Engine) -> Data:
  Engine{prog, fuel, _, _, _} = e
  {R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}}) == R.Dt{Nil{}, False{}} : R.Dt}

def moved.trace(+s: String, +c: U32, +k: U32, e: Engine, dead: Dead(c, k, e)) ->
    {verdict(SCon{Chr{c}, s}, k, e) == verdict(s, crossed.kind(1n, SCon{Chr{c}, s}, k, e), e) : Bool}:
  Engine{+prog, +fuel, +wb, _, _} = e
  +go = R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}})
  %Equal.sym(R.Dt, go, R.Dt{Nil{}, False{}}, dead) :
    {R.dt.hit(_) || Trace.trace(s, Learn.target(_, wb, c), prog, fuel, wb) == Trace.trace(s, R.dk.key(R.dk.of(wb, c), Nil{}), prog, fuel, wb) : Bool}
  {==}

type Place is Data:
  Place{s: String, p: U32, i: U32, k: U32}

def index(pos: Place) -> U32:
  Place{_, _, i, _} = pos
  i

def kind(pos: Place) -> U32:
  Place{_, _, _, k} = pos
  k

def word.boundaries(e: Engine) -> Bool:
  Engine{_, _, wb, _, _} = e
  wb

# Each crossed scalar really has an empty, nonaccepting DFA edge. The
# path lets capture replay use the same skip evidence as Boolean search.
type DeadPath<-e: Engine, -a: Place, -b: Place> is Data:
  DeadStep{c: U32, s: String, p: U32, i: U32, k: U32, j: U32,
    head: {a == Place{SCon{Chr{c}, s}, p, i, k} : Place},
    tail: {b == Place{s, (p + 1 : U32), j, R.dk.of(word.boundaries(e), c)} : Place},
    dead: Dead(c, k, e)}
  DeadJoin{mid: Place, before: DeadPath<e, a, mid>, after: DeadPath<e, mid, b>}

type Motion is Data:
  Still{}
  Crossed{last: U32}

def Witness(m: Motion, +src: Input.Source, +e: Engine, +before: Place, after: Place) -> Data:
  match m:
    case Still{}:
      {before == after : Place}
    case Crossed{+last}:
      Place{+s, +p, +j, +k} = after
      +Sigma<N.lt(U32.to_nat(index(before)), U32.to_nat(j)), _ =>
        +Sigma<Idle.Position(Input.source.whole(src), s, p, j, last), _ =>
          +Sigma<{k == R.dk.of(word.boundaries(e), last) : U32}, _ => DeadPath<e, before, after>>>>

def MotionOf(+src: Input.Source, +e: Engine, +before: Place, +after: Place) -> Data:
  +Sigma<Motion, m => Witness(m, src, e, before, after)>

def motion.compose(m: Motion, q: Motion, +src: Input.Source, +e: Engine, +a: Place, +b: Place, +c: Place,
    left: Witness(m, src, e, a, b), right: Witness(q, src, e, b, c)) -> MotionOf(src, e, a, c):
  match m q:
    case Still{} _:
      %Equal.sym(Place, a, b, left) : MotionOf(src, e, _, c)
      (q, right)
    case Crossed{+last} Still{}:
      %right : MotionOf(src, e, a, _)
      (Crossed{last}, left)
    case Crossed{_} Crossed{+last}:
      Place{_, _, +j, _} = b
      Place{+s, +p, +k, +kind} = c
      (before, (_, (_, left_path))) = left
      (after, (at, (eq, right_path))) = right
      (Crossed{last}, (N.lt_trans(U32.to_nat(index(a)), U32.to_nat(j), U32.to_nat(k), before, after),
        (at, (eq, DeadJoin{b, left_path, right_path}))))

def motion.join(+src: Input.Source, +e: Engine, +a: Place, +b: Place, +c: Place,
    left: MotionOf(src, e, a, b), right: MotionOf(src, e, b, c)) -> MotionOf(src, e, a, c):
  (m, x) = left
  (q, y) = right
  motion.compose(m, q, src, e, a, b, c, x, y)

def motion.step(+src: Input.Source, +e: Engine, +c: U32, +s: String, +p: U32, +i: U32, +k: U32, +j: U32,
    step: Idle.Position(Input.source.whole(src), s, (p + 1 : U32), j, c), order: N.lt(U32.to_nat(i), U32.to_nat(j)),
    dead: Dead(c, k, e)) ->
    MotionOf(src, e, Place{SCon{Chr{c}, s}, p, i, k}, Place{s, (p + 1 : U32), j, R.dk.of(word.boundaries(e), c)}):
  (Crossed{c}, (order, (step, ({==}, DeadStep{c, s, p, i, k, j, {==}, {==}, dead}))))

def Ascii(+n: Nat, +s: String, +src: Input.Source, +p: U32, +i: U32, +k: U32, +e: Engine) -> Data:
  +tail = String.drop(s, n)
  +kind = crossed.kind(n, s, k, e)
  +p2 = Packed.advance(n, p)
  +i2 = Packed.advance(n, i)
  +Sigma<Input.At(Input.source.whole(src), tail, p2, i2), _ =>
    +Sigma<safe(tail, kind, e), _ =>
      +Sigma<MotionOf(src, e, Place{s, p, i, k}, Place{tail, p2, i2, kind}), _ =>
        {verdict(s, k, e) == verdict(tail, kind, e) : Bool}>>>

def ascii.lift(+n: Nat, +s: String, +src: Input.Source, +c: U32, +p: U32, +i: U32, +k: U32, e: Engine, dead: Dead(c, k, e),
    motion: MotionOf(src, e, Place{SCon{Chr{c}, s}, p, i, k}, Place{s, (p + 1 : U32), (i + 1 : U32), crossed.kind(1n, SCon{Chr{c}, s}, k, e)}),
    rest: Ascii(n, s, src, (p + 1 : U32), (i + 1 : U32), crossed.kind(1n, SCon{Chr{c}, s}, k, e), e)) ->
    Ascii(1n+n, SCon{Chr{c}, s}, src, p, i, k, e):
  Engine{+prog, +fuel, +wb, +m, +sets} = e
  (at, (safe, (later, eq))) = rest
  +e0 = {Engine{prog, fuel, wb, m, sets} : Engine}
  +k2 = R.dk.of(wb, c)
  +p2 = (p + 1 : U32)
  +i2 = (i + 1 : U32)
  +tail = String.drop(s, n)
  +kind = crossed.kind(n, s, k2, e0)
  +dst = {Place{tail, Packed.advance(n, p2), Packed.advance(n, i2), kind} : Place}
  (at, (safe, (motion.join(src, e0, Place{SCon{Chr{c}, s}, p, i, k}, Place{s, p2, i2, k2}, dst, motion, later),
    Equal.trans(Bool, verdict(SCon{Chr{c}, s}, k, e0), verdict(s, k2, e0),
      verdict(tail, kind, e0), moved.trace(s, c, k, e0, dead), eq))))

def ascii.follow(+n: Nat, +s: String, src: Input.Source, +p: U32, +i: U32, +k: U32, e: Engine,
    +bounds: Input.Bound(src), +at: Input.At(Input.source.whole(src), s, p, i),
    rejected: Cursor.Rejected(n, s, table(e)), okay: safe(s, k, e)) ->
    Ascii(n, s, src, p, i, k, e):
  match n s:
    case 0n SNil{}:
      Engine{_, _, _, _, _} = e
      (at, (okay, ((Still{}, {==}), {==})))
    case 0n SCon{_, _}:
      Engine{_, _, _, _, _} = e
      (at, (okay, ((Still{}, {==}), {==})))
    case 1n+f SNil{}:
      Empty.absurd(Ascii(1n+f, SNil{}, src, p, i, k, e), rejected)
    case 1n+ +f SCon{Chr{+c}, +tail}:
      Input.Source{+whole, +len, +limit} = src
      Engine{+prog, +fuel, +wb, +m, +sets} = e
      (fit, (bytes, (code, _))) = bounds
      (+miss, remaining) = rejected
      (guard, safe_tail) = okay
      +env = {Engine{prog, fuel, wb, m, sets} : Engine}
      +ss = {Input.Source{whole, len, limit} : Input.Source}
      +p2 = (p + 1 : U32)
      +i2 = (i + 1 : U32)
      +k2 = R.dk.of(wb, c)
      +dead = Skip.guard(R.lead.has(c, m, sets), R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}}), PikeSkip.lead.miss(c, m, sets, miss), guard)
      +next : Idle.Position(whole, tail, p2, i2, c) = (
        %Idle.missed.width(U32.is_lt(c, 128), c, m, {==}, miss) : Idle.Position(whole, tail, p2, (i + _ : U32), c)
        Input.advance(whole, c, tail, p, i, limit, fit, bytes, code, at))
      order : N.lt(U32.to_nat(i), U32.to_nat(i2)) = (
        %Idle.missed.width(U32.is_lt(c, 128), c, m, {==}, miss) : N.lt(U32.to_nat(i), U32.to_nat((i + _ : U32)))
        Position.step.strict(ss, c, tail, p, i, bounds, at))
      ascii.lift(f, tail, ss, c, p, i, k, env, dead,
        motion.step(ss, env, c, tail, p, i, k, i2, next, order, dead),
        ascii.follow(f, tail, ss, p2, i2, k2, env, bounds, Input.at.idle(whole, tail, p2, i2, c, next), remaining, safe_tail))

def AsciiResult(+s: String, src: Input.Source, +p: U32, +i: U32, +k: U32, e: Engine, -r: Array<U32> & U32) -> Type:
  +t = Idle.tree(Input.source.whole(src))
  (&n: Nat -> Ascii(n, s, src, p, i, k, e) &
    {r == (T.reify(U32, t), Packed.advance(n, i)) : Array<U32> & U32})

def ascii.certify(+s: String, src: Input.Source, +p: U32, +i: U32, +k: U32, +e: Engine,
    +bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), s, p, i),
    okay: safe(s, k, e), -r: Array<U32> & U32,
    moved: Cursor.Relocated(Input.source.whole(src), s, Idle.tree(Input.source.whole(src)), Input.source.len(src), p, i, table(e), r)) ->
    AsciiResult(s, src, p, i, k, e, r):
  Input.Source{+whole, +len, +limit} = src
  (+n, ((rejected, _), result)) = moved
  (n, (ascii.follow(n, s, Input.Source{whole, len, limit}, p, i, k, e, bounds, at, rejected, okay), result))

def ascii.from(+s: String, src: Input.Source, +p: U32, +i: U32, +k: U32, +e: Engine,
    +bounds: Input.Bound(src), +at: Input.At(Input.source.whole(src), s, p, i),
    valid: S.scalars(s), okay: safe(s, k, e)) ->
    AsciiResult(s, src, p, i, k, e, R.skip.from(T.reify(U32, Idle.tree(Input.source.whole(src))), Input.source.len(src), i, table(e))):
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (code, (size, packed)))) = bounds
  (pre, (split, (place, byte))) = at
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +t = Idle.tree(whole)
  +m = table(e)
  ready = Align.ready(s, whole, pre, t, len, p, i, limit, fit, bytes, code, packed, split, place, byte, valid)
  within = Input.within(whole, s, len, p, i, limit, fit, bytes, size, at)
  ascii.certify(s, ss, p, i, k, e, bounds, at, okay, R.skip.from(T.reify(U32, t), len, i, m),
    Cursor.relocate(whole, s, t, len, p, i, m, within, ready))

def PlaceOK(src: Input.Source, e: Engine, pos: Place) -> Data:
  Place{+s, +p, +i, +k} = pos
  +Sigma<Input.At(Input.source.whole(src), s, p, i), _ => +Sigma<S.scalars(s), _ => safe(s, k, e)>>

def answer(e: Engine, pos: Place) -> Bool:
  Place{s, _, _, k} = pos
  verdict(s, k, e)

def buffer(src: Input.Source) -> Array<U32>:
  T.reify(U32, Idle.tree(Input.source.whole(src)))

def ResultAt(+src: Input.Source, +e: Engine, +pos: Place, -r: Array<U32> & U32) -> Type:
  (&dst: Place -> PlaceOK(src, e, dst) &
    {answer(e, pos) == answer(e, dst) : Bool} &
    MotionOf(src, e, pos, dst) &
    {r == (buffer(src), index(dst)) : Array<U32> & U32})

def stationary(+src: Input.Source, +e: Engine, +pos: Place, ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, (buffer(src), index(pos))):
  (pos, (ok, ({==}, ((Still{}, {==}), {==}))))

def transfer(+src: Input.Source, +e: Engine, +a: Place, +b: Place, -r: Array<U32> & U32,
    same: {answer(e, a) == answer(e, b) : Bool}, motion: MotionOf(src, e, a, b), next: ResultAt(src, e, b, r)) -> ResultAt(src, e, a, r):
  (+dst, (ok, (ans, (later, eq)))) = next
  (dst, (ok, (Equal.trans(Bool, answer(e, a), answer(e, b), answer(e, dst), same, ans),
    (motion.join(src, e, a, b, dst, motion, later), eq))))

def ascii.finish(+src: Input.Source, +e: Engine, +s: String, +p: U32, +i: U32, +k: U32,
    valid: S.scalars(s), -r: Array<U32> & U32, moved: AsciiResult(s, src, p, i, k, e, r)) ->
    ResultAt(src, e, Place{s, p, i, k}, r):
  (+n, ((next, (safe2, (motion, eq))), result)) = moved
  +dst = {Place{String.drop(s, n), Packed.advance(n, p), Packed.advance(n, i), crossed.kind(n, s, k, e)} : Place}
  (dst, ((next, (Input.drop.scalars(n, s, valid), safe2)), (eq, (motion, result))))

def ascii.result(+src: Input.Source, +e: Engine, pos: Place, +bounds: Input.Bound(src), ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, R.skip.from(buffer(src), Input.source.len(src), index(pos), table(e))):
  Place{+s, +p, +i, +k} = pos
  (at, (+valid, okay)) = ok
  ascii.finish(src, e, s, p, i, k, valid, R.skip.from(buffer(src), Input.source.len(src), i, table(e)),
    ascii.from(s, src, p, i, k, e, bounds, at, valid, okay))

def packed.read(+src: Input.Source, +i: U32, +d: R.Dc, eq: Input.Read(src, i, d)) ->
    {R.dec.pack(buffer(src), Input.source.len(src), i) == (buffer(src), R.dc.pack(d)) : Array<U32> & U32}:
  Input.Source{+whole, +len, _} = src
  -a = T.reify(U32, Idle.tree(whole))
  Equal.cong(Array<U32> & R.Dc, Array<U32> & U32, R.dec.pack.of, R.dec(a, len, i), (a, d), eq)


def read.cons(+src: Input.Source, +c: U32, +s: String, +p: U32, +i: U32,
    bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), SCon{Chr{c}, s}, p, i), valid: S.scalars(SCon{Chr{c}, s})) ->
    Input.Read(src, i, R.Dc{c, R.u8w(c)}):
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (_, (_, packed)))) = bounds
  (+pre, (+split, (_, place))) = at
  (scalar, tail) = valid
  +t = Idle.tree(whole)
  +d = {R.Dc{c, R.u8w(c)} : R.Dc}
  Align.read.at(i, pre, len, t, d, E.utf8.encode(whole), packed, place,
    Align.encoded.read(whole, pre, c, s, limit, fit, split, bytes, scalar, tail))

def read.nil(+src: Input.Source, +p: U32, +i: U32, bounds: Input.Bound(src),
    at: Input.At(Input.source.whole(src), SNil{}, p, i)) -> Input.Read(src, i, R.DEnd{}):
  Input.Source{+whole, +len, +limit} = src
  (fit, (bytes, (_, (_, packed)))) = bounds
  (+pre, (split, (_, place))) = at
  Align.read.at(i, pre, len, Idle.tree(whole), R.DEnd{}, E.utf8.encode(whole), packed, place,
    Align.encoded.empty(whole, pre, limit, fit, bytes, split))

def sets(e: Engine) -> List<&2, R.Inst>:
  Engine{_, _, _, _, xs} = e
  xs

def wide.run(+f: Nat, +ph: U32, r: Array<U32> & U32, +src: Input.Source, +e: Engine, i: U32) -> Array<U32> & U32:
  R.skip.wide(f, ph, r, Input.source.len(src), i, table(e), sets(e))

def phase.zero(+f: Nat, +src: Input.Source, +e: Engine, +pos: Place) -> Array<U32> & U32:
  wide.run(f, 0, R.dec.pack(buffer(src), Input.source.len(src), index(pos)), src, e, index(pos))

def phase.one(+f: Nat, +src: Input.Source, +e: Engine, +pos: Place, -r: Array<U32> & U32,
    prev: ResultAt(src, e, pos, r),
    next: @+dst:Place -> PlaceOK(src, e, dst) -> ResultAt(src, e, dst, phase.zero(f, src, e, dst))) ->
    ResultAt(src, e, pos, wide.run(1n+f, 1, r, src, e, index(pos))):
  (+dst, (ok, (ans, (motion, eq)))) = prev
  %Equal.sym(Array<U32> & U32, r, (buffer(src), index(dst)), eq) : ResultAt(src, e, pos, wide.run(1n+f, 1, _, src, e, index(pos)))
  transfer(src, e, pos, dst, phase.zero(f, src, e, dst), ans, motion, next(dst, ok))

def phase.stop(+f: Nat, +src: Input.Source, +e: Engine, +pos: Place, -r: Array<U32> & U32,
    prev: ResultAt(src, e, pos, r)) -> ResultAt(src, e, pos, wide.run(1n+f, 2, r, src, e, index(pos))):
  prev

def skip.ascii(+src: Input.Source, +e: Engine, i: U32) -> Array<U32> & U32:
  R.skip.from(buffer(src), Input.source.len(src), i, table(e))

def after.pack(+f: Nat, +stop: Bool, +w: U32, +src: Input.Source, +e: Engine, +pos: Place) -> Array<U32> & U32:
  +i = index(pos)
  wide.run(f, Bool.pick(U32, stop, 2, 1), skip.ascii(src, e, Bool.pick(U32, stop, i, (i + w : U32))), src, e, i)

def stop(+w: U32, +c: U32, e: Engine) -> Bool:
  U32.is_eq(w, 0) || U32.is_lt(c, 128) || R.starts(sets(e), c)

def phase.unpacked(+f: Nat, +src: Input.Source, +e: Engine, +pos: Place, +d: R.Dc, +w: U32, +c: U32,
    rd: Input.Read(src, index(pos), d), width: {U32.shrn(R.dc.pack(d), 24n) == w : U32},
    code: {U32.and(R.dc.pack(d), 16777215) == c : U32},
    next: ResultAt(src, e, pos, after.pack(f, stop(w, c, e), w, src, e, pos))) ->
    ResultAt(src, e, pos, phase.zero(1n+f, src, e, pos)):
  +i = index(pos)
  -a = buffer(src)
  +cw = R.dc.pack(d)
  %Equal.sym(Array<U32> & U32, R.dec.pack(a, Input.source.len(src), i), (a, cw), packed.read(src, i, d, rd)) :
    ResultAt(src, e, pos, wide.run(1n+f, 0, _, src, e, i))
  %Equal.sym(U32, U32.shrn(cw, 24n), w, width) : ResultAt(src, e, pos, after.pack(f, stop(_, U32.and(cw, 16777215), e), _, src, e, pos))
  %Equal.sym(U32, U32.and(cw, 16777215), c, code) : ResultAt(src, e, pos, after.pack(f, stop(w, _, e), w, src, e, pos))
  next

def and.false(b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def miss.wide(+c: U32, +e: Engine,
    rejected: {(U32.is_lt(c, 128) || R.starts(sets(e), c)) == False{} : Bool}) -> {R.lead.has(c, table(e), sets(e)) == False{} : Bool}:
  %Equal.sym(Bool, (U32.is_lt(c, 128) || R.starts(sets(e), c)), False{}, rejected) : {(R.asc.has(c, table(e)) && _) == False{} : Bool}
  and.false(R.asc.has(c, table(e)))

def step.wide(+src: Input.Source, e: Engine, +c: U32, +s: String, +p: U32, +i: U32, +k: U32,
    +bounds: Input.Bound(src), ok: PlaceOK(src, e, Place{SCon{Chr{c}, s}, p, i, k}),
    miss: {R.lead.has(c, table(e), sets(e)) == False{} : Bool}) ->
    ResultAt(src, e, Place{SCon{Chr{c}, s}, p, i, k},
      skip.ascii(src, e, (i + R.u8w(c) : U32))):
  Input.Source{+whole, +len, +limit} = src
  Engine{+prog, +fuel, +wb, +m, +xs} = e
  (fit, (bytes, (code, _))) = bounds
  (+at, ((_, valid), (guard, safe2))) = ok
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +ee = {Engine{prog, fuel, wb, m, xs} : Engine}
  +pos = {Place{SCon{Chr{c}, s}, p, i, k} : Place}
  +p2 = (p + 1 : U32)
  +i2 = (i + R.u8w(c) : U32)
  +dst = {Place{s, p2, i2, R.dk.of(wb, c)} : Place}
  +moved = Input.advance(whole, c, s, p, i, limit, fit, bytes, code, at)
  +dead = Skip.guard(R.lead.has(c, m, xs), R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}}), miss, guard)
  transfer(ss, ee, pos, dst, skip.ascii(ss, ee, i2), moved.trace(s, c, k, ee, dead),
    motion.step(ss, ee, c, s, p, i, k, i2, moved, Position.step.strict(ss, c, s, p, i, bounds, at), dead),
    ascii.result(ss, ee, dst, bounds, (Input.at.idle(whole, s, p2, i2, c, moved), (valid, safe2))))

def phase.select(hit: Bool, +f: Nat, +src: Input.Source, +e: Engine, +c: U32, +s: String, +p: U32, +i: U32, +k: U32,
    +bounds: Input.Bound(src), ok: PlaceOK(src, e, Place{SCon{Chr{c}, s}, p, i, k}),
    rejected: {(U32.is_lt(c, 128) || R.starts(sets(e), c)) == hit : Bool},
    next: @+dst:Place -> PlaceOK(src, e, dst) -> ResultAt(src, e, dst, phase.zero(f, src, e, dst))) ->
    ResultAt(src, e, Place{SCon{Chr{c}, s}, p, i, k}, after.pack(1n+f, hit, R.u8w(c), src, e, Place{SCon{Chr{c}, s}, p, i, k})):
  match hit:
    case True{}:
      +pos = {Place{SCon{Chr{c}, s}, p, i, k} : Place}
      phase.stop(f, src, e, pos, skip.ascii(src, e, i), ascii.result(src, e, pos, bounds, ok))
    case False{}:
      +pos = {Place{SCon{Chr{c}, s}, p, i, k} : Place}
      phase.one(f, src, e, pos, skip.ascii(src, e, (i + R.u8w(c) : U32)),
        step.wide(src, e, c, s, p, i, k, bounds, ok, miss.wide(c, e, rejected)), next)

def phase.width(+f: Nat, +src: Input.Source, +e: Engine, +c: U32, +s: String, +p: U32, +i: U32, +k: U32,
    +bounds: Input.Bound(src), +ok: PlaceOK(src, e, Place{SCon{Chr{c}, s}, p, i, k}), +obs: Input.Read(src, i, R.Dc{c, R.u8w(c)}),
    +fit: N.lt(U32.to_nat(c), L.pow2(24n)), width: Width(R.u8w(c)),
    next: @+dst:Place -> PlaceOK(src, e, dst) -> ResultAt(src, e, dst, phase.zero(f, src, e, dst))) ->
    ResultAt(src, e, Place{SCon{Chr{c}, s}, p, i, k}, phase.zero(2n+f, src, e, Place{SCon{Chr{c}, s}, p, i, k})):
  (nz, fits) = width
  +w = R.u8w(c)
  +pos = {Place{SCon{Chr{c}, s}, p, i, k} : Place}
  ready : ResultAt(src, e, pos, after.pack(1n+f, stop(w, c, e), w, src, e, pos)) = (
    %Equal.sym(Bool, U32.is_eq(w, 0), False{}, nz) :
      ResultAt(src, e, pos, after.pack(1n+f, (_ || U32.is_lt(c, 128) || R.starts(sets(e), c)), w, src, e, pos))
    phase.select(U32.is_lt(c, 128) || R.starts(sets(e), c), f, src, e, c, s, p, i, k, bounds, ok, {==}, next))
  phase.unpacked(1n+f, src, e, pos, R.Dc{c, w}, w, c, obs, pack.width(c, w, fit, fits), pack.code(c, w, fit), ready)

def phase.step(s: String, +f: Nat, +src: Input.Source, +e: Engine, +p: U32, +i: U32, +k: U32,
    +bounds: Input.Bound(src), +ok: PlaceOK(src, e, Place{s, p, i, k}),
    next: @+dst:Place -> PlaceOK(src, e, dst) -> ResultAt(src, e, dst, phase.zero(f, src, e, dst))) ->
    ResultAt(src, e, Place{s, p, i, k}, phase.zero(2n+f, src, e, Place{s, p, i, k})):
  match s:
    case SNil{}:
      (at, _) = ok
      +pos = {Place{SNil{}, p, i, k} : Place}
      phase.unpacked(1n+f, src, e, pos, R.DEnd{}, 0, 0, read.nil(src, p, i, bounds, at), {==}, {==},
        phase.stop(f, src, e, pos, skip.ascii(src, e, i), ascii.result(src, e, pos, bounds, ok)))
    case SCon{Chr{+c}, +t}:
      (at, ((+scalar, valid), _)) = ok
      phase.width(f, src, e, c, t, p, i, k, bounds, ok,
        read.cons(src, c, t, p, i, bounds, at, (scalar, valid)), scalar.fit(c, scalar), width.scalar(c), next)

def zero.array(+ph: U32, +t: T.Tree<U32>, +len: U32, +m: R.Asc, +xs: List<&2, R.Inst>, +i: U32, +j: U32,
    -r: Array<U32> & U32, got: Raw.Exact(U32.to_nat((len - j : U32)), t, len, j, m, r)) ->
    {R.skip.wide(0n, ph, r, len, i, m, xs) == (T.reify(U32, t), i) : Array<U32> & U32}:
  (+n, (_, (_, (_, eq)))) = got
  %Equal.sym(Array<U32> & U32, r, (T.reify(U32, t), Packed.advance(n, j)), eq) :
    {R.skip.wide(0n, ph, _, len, i, m, xs) == (T.reify(U32, t), i) : Array<U32> & U32}
  {==}

def zero.skip(+flag: Bool, +w: U32, src: Input.Source, e: Engine, +pos: Place, ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, after.pack(0n, flag, w, src, e, pos)):
  Input.Source{+whole, +len, +limit} = src
  Engine{+prog, +fuel, +wb, +m, +xs} = e
  +ss = {Input.Source{whole, len, limit} : Input.Source}
  +ee = {Engine{prog, fuel, wb, m, xs} : Engine}
  +t = Idle.tree(whole)
  +i = index(pos)
  +j = Bool.pick(U32, flag, i, (i + w : U32))
  +ph = Bool.pick(U32, flag, 2, 1)
  (pos, (ok, ({==}, ((Still{}, {==}), zero.array(ph, t, len, m, xs, i, j, R.skip.from(T.reify(U32, t), len, j, m), Raw.from(t, len, j, m))))))

def short.fuel(one: Bool) -> Nat:
  Bool.pick(Nat, one, 1n, 0n)

def zero.decoded(one: Bool, +src: Input.Source, +e: Engine, +pos: Place, +d: R.Dc,
    rd: Input.Read(src, index(pos), d), ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, phase.zero(short.fuel(one), src, e, pos)):
  match one:
    case False{}:
      +i = index(pos)
      -a = buffer(src)
      %Equal.sym(Array<U32> & U32, R.dec.pack(a, Input.source.len(src), i), (a, R.dc.pack(d)), packed.read(src, i, d, rd)) :
        ResultAt(src, e, pos, wide.run(0n, 0, _, src, e, i))
      stationary(src, e, pos, ok)
    case True{}:
      +cw = R.dc.pack(d)
      +w = U32.shrn(cw, 24n)
      +c = U32.and(cw, 16777215)
      phase.unpacked(0n, src, e, pos, d, w, c, rd, {==}, {==}, zero.skip(stop(w, c, e), w, src, e, pos, ok))

def phase.short(s: String, +one: Bool, +src: Input.Source, +e: Engine, +p: U32, +i: U32, +k: U32,
    bounds: Input.Bound(src), +ok: PlaceOK(src, e, Place{s, p, i, k})) ->
    ResultAt(src, e, Place{s, p, i, k}, phase.zero(short.fuel(one), src, e, Place{s, p, i, k})):
  match s:
    case SNil{}:
      (at, _) = ok
      zero.decoded(one, src, e, Place{SNil{}, p, i, k}, R.DEnd{}, read.nil(src, p, i, bounds, at), ok)
    case SCon{Chr{+c}, +t}:
      (at, (valid, _)) = ok
      zero.decoded(one, src, e, Place{SCon{Chr{c}, t}, p, i, k}, R.Dc{c, R.u8w(c)}, read.cons(src, c, t, p, i, bounds, at, valid), ok)

def phase.prove(f: Nat, +src: Input.Source, +e: Engine, pos: Place, +bounds: Input.Bound(src), ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, phase.zero(f, src, e, pos)):
  match f:
    case 0n:
      Place{s, p, i, k} = pos
      phase.short(s, False{}, src, e, p, i, k, bounds, ok)
    case 1n:
      Place{s, p, i, k} = pos
      phase.short(s, True{}, src, e, p, i, k, bounds, ok)
    case 2n+ +g:
      Place{s, p, i, k} = pos
      phase.step(s, g, src, e, p, i, k, bounds, ok, +dst => proof => phase.prove(g, src, e, dst, bounds, proof))

# The shipped skip returns the original array at a scalar boundary, with the
# same DFA answer as the starting idle state.
def wide(+f: Nat, +src: Input.Source, +e: Engine, +pos: Place, +bounds: Input.Bound(src), ok: PlaceOK(src, e, pos)) ->
    ResultAt(src, e, pos, wide.run(1n+f, 1, skip.ascii(src, e, index(pos)), src, e, index(pos))):
  phase.one(f, src, e, pos, skip.ascii(src, e, index(pos)), ascii.result(src, e, pos, bounds, ok),
    +dst => proof => phase.prove(f, src, e, dst, bounds, proof))
