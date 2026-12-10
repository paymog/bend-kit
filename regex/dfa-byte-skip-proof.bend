import Base
import ./regex.bend as R
import ./byte-pike-idle-proof.bend as Idle
import ./byte-pike-run-proof.bend as Input
import ./byte-pike-skip-proof.bend as PikeSkip
import ./byte-skip-cursor-proof.bend as Cursor
import ./dfa-cache-trace-proof.bend as Trace
import ./dfa-learn-proof.bend as Learn
import ./dfa-skip-proof.bend as Skip
import ../bytes/append-proof.bend as Packed
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import ../encoding/utf8-spec.bend as S
import ../encoding/utf8-arithmetic-proof.bend as Arith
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

def Ascii(+n: Nat, +s: String, +src: Input.Source, +p: U32, +i: U32, +k: U32, +e: Engine) -> Data:
  +tail = String.drop(s, n)
  +kind = crossed.kind(n, s, k, e)
  +Sigma<Input.At(Input.source.whole(src), tail, Packed.advance(n, p), Packed.advance(n, i)), _ =>
    +Sigma<safe(tail, kind, e), _ => {verdict(s, k, e) == verdict(tail, kind, e) : Bool}>>

def ascii.lift(+n: Nat, +s: String, +src: Input.Source, +c: U32, +p: U32, +i: U32, +k: U32, e: Engine, dead: Dead(c, k, e),
    rest: Ascii(n, s, src, (p + 1 : U32), (i + 1 : U32), crossed.kind(1n, SCon{Chr{c}, s}, k, e), e)) ->
    Ascii(1n+n, SCon{Chr{c}, s}, src, p, i, k, e):
  Engine{+prog, +fuel, +wb, +m, +sets} = e
  (at, (safe, eq)) = rest
  +e0 = {Engine{prog, fuel, wb, m, sets} : Engine}
  +k2 = R.dk.of(wb, c)
  (at, (safe, Equal.trans(Bool, verdict(SCon{Chr{c}, s}, k, e0), verdict(s, k2, e0),
    verdict(String.drop(s, n), crossed.kind(n, s, k2, e0), e0), moved.trace(s, c, k, e0, dead), eq)))

def ascii.follow(+n: Nat, +s: String, src: Input.Source, +p: U32, +i: U32, +k: U32, e: Engine,
    +bounds: Input.Bound(src), at: Input.At(Input.source.whole(src), s, p, i),
    rejected: Cursor.Rejected(n, s, table(e)), okay: safe(s, k, e)) ->
    Ascii(n, s, src, p, i, k, e):
  match n s:
    case 0n SNil{}:
      Engine{_, _, _, _, _} = e
      (at, (okay, {==}))
    case 0n SCon{_, _}:
      Engine{_, _, _, _, _} = e
      (at, (okay, {==}))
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
      dead = Skip.guard(R.lead.has(c, m, sets), R.dfa.go(prog, fuel, R.dk.key(k, Nil{}), Some{Chr{c}}), PikeSkip.lead.miss(c, m, sets, miss), guard)
      next : Idle.Position(whole, tail, p2, i2, c) = (
        %Idle.missed.width(U32.is_lt(c, 128), c, m, {==}, miss) : Idle.Position(whole, tail, p2, (i + _ : U32), c)
        Input.advance(whole, c, tail, p, i, limit, fit, bytes, code, at))
      ascii.lift(f, tail, ss, c, p, i, k, env, dead,
        ascii.follow(f, tail, ss, p2, i2, k2, env, bounds, Input.at.idle(whole, tail, p2, i2, c, next), remaining, safe_tail))
