import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ../bits/field-proof.bend as F
import ./protobuf.bend as P
import ./tag-proof.bend as Tag
import ./byte-append-proof.bend as Append
import ./varint-encode-proof.bend as Writer
import ./varint-width-proof.bend as Width

def normal(+v: U32) -> {U32.and(U32.and(v, 127), 127) == U32.and(v, 127) : U32}:
  +x = U32.and(v, 127)
  %Equal.sym(U32, x, U32{F.low(32n, 7n, F.word(v))}, F.and_mask_word(v, 7)) : {U32.and(_, 127) == _ : U32}
  %Equal.sym(U32, U32.and(U32{F.low(32n, 7n, F.word(v))}, 127), U32{F.low(32n, 7n, F.low(32n, 7n, F.word(v)))}, F.and_mask_word(U32{F.low(32n, 7n, F.word(v))}, 7)) :
    {_ == U32{F.low(32n, 7n, F.word(v))} : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, F.low(32n, 7n, F.low(32n, 7n, F.word(v))), F.low(32n, 7n, F.word(v)), F.low_idem(32n, 7n, F.word(v)))

def small(+v: U32, h: {U32.is_lt(v, 128) == True{} : Bool}) -> {U32.and(v, 127) == v : U32}:
  Tag.fitted(v, 7, (%L.u32_le_nat_sym(v, 127) : {_ == True{} : Bool};
    N.le_of_lt_succ(U32.to_nat(v), 127n, (%L.u32_is_lt_nat(v, 128) : {_ == True{} : Bool}; h))))

def b8(+v: U32, fit: Width.Fits(8n, v)) -> {B.b8(v) == v : U32}:
  %Equal.sym(U32, B.b8(v), U32{F.low(32n, 8n, F.word(v))}, F.and_mask_word(v, 8)) : {_ == v : U32}
  Tag.word_eq(U32{F.low(32n, 8n, F.word(v))}, v, fit)

def prefix(w: P.Word64, h: {P.write_varint.done(w) == True{} : Bool}) ->
    {U32.is_zero(Width.hi(w)) == True{} : Bool} & {U32.is_lt(Width.lo(w), 128) == True{} : Bool}:
  P.Word64{+hi, +lo} = w
  +h = h
  (BoolProof.eq_true_of_and_left(U32.is_zero(hi), U32.is_lt(lo, 128), h), BoolProof.eq_true_of_and_right(U32.is_zero(hi), U32.is_lt(lo, 128), h))

def high_bit(+v: U32) -> {U32.shrn(Writer.continuation(v), 7n) == 1 : U32}:
  +d = U32.and(v, 127)
  %Equal.sym(U32, U32.or(d, 128), U32.or(128, d), Append.or_comm(d, 128)) : {U32.shrn(_, 7n) == 1 : U32}
  Tag.high_part(1, d, 7, 25, {==}, {==}, normal(v))

def same_digit(+v: U32) -> {U32.and(Writer.continuation(v), 127) == U32.and(v, 127) : U32}:
  +d = U32.and(v, 127)
  %Equal.sym(U32, U32.or(d, 128), U32.or(128, d), Append.or_comm(d, 128)) : {U32.and(_, 127) == d : U32}
  Tag.low_part(1, d, 7, normal(v))

def continuing(flag: Bool, +v: U32, e: {U32.is_lt(Writer.continuation(v), 128) == flag : Bool}) -> {flag == False{} : Bool}:
  match flag:
    case False{}: {==}
    case True{}:
      +b = Writer.continuation(v)
      zero : {U32.shrn(b, 7n) == 0 : U32} = F.prefix_shr_zero(b, 7, F.prefix_clean(b, 7, Tag.low_fit(b, 7, small(b, e))))
      neq : {1 == 0 : U32} = Equal.trans(U32, 1, U32.shrn(b, 7n), 0, Equal.sym(U32, U32.shrn(b, 7n), 1, high_bit(v)), zero)
      Empty.absurd({True{} == False{} : Bool}, BoolProof.false_ne_true()(Equal.cong(U32, Bool, x => U32.is_zero(x), 1, 0, neq)))

def more(+v: U32) -> {U32.is_lt(Writer.continuation(v), 128) == False{} : Bool}:
  continuing(U32.is_lt(Writer.continuation(v), 128), v, {==})

def more_octet(+v: U32) -> {B.b8(Writer.continuation(v)) == Writer.continuation(v) : U32}:
  +d = U32.and(v, 127)
  +a = F.word(d)
  +b = F.word(128)
  b8(Writer.continuation(v),
    (%Equal.sym(Word(32n), F.word(Writer.continuation(v)), Word.or(32n, a, b), F.word_or(d, 128)) : {F.low(32n, 8n, _) == _ : Word(32n)};
    F.prefix_or(32n, 8n, a, b, Width.grow(7n, 8n, d, {==}, Tag.low_fit(d, 7, normal(v))), {==})))

def last_octet(+v: U32, h: {U32.is_lt(v, 128) == True{} : Bool}) -> {B.b8(v) == v : U32}:
  b8(v, Width.grow(7n, 8n, v, {==}, Tag.low_fit(v, 7, small(v, h))))
