# A value not above 255 has a zero high byte, so the header mask leaves it unchanged.
import Base
import ../bits/field-proof.bend as Field
import ./frame-len-proof.bend as Len
import ./frame-len-read.bend as Read
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def ones(n: Nat, +k: Nat, t: Word(k)) -> Word(Nat.add(n, k)):
  match n:
    case 0n:
      t
    case 1n+p:
      WCon{True{}, ones(p, k, t)}

def shape() -> {Field.word(255) == ones(8n, 24n, Word.zero(24n)) : Word(32n)}:
  {==}

def skip(k: Nat, +n: Nat, t: Word(n), h: Len.High(0n, n, t)) -> Len.High(k, Nat.add(k, n), ones(k, n, t)):
  match k:
    case 0n:
      h
    case 1n+p:
      skip(p, n, t, h)

def bound() -> Len.High(8n, 32n, Field.word(255)):
  %Equal.sym(Word(32n), Field.word(255), ones(8n, 24n, Word.zero(24n)), shape()) : Len.High(8n, 32n, _)
  skip(8n, 24n, Word.zero(24n), Len.high_zero_word(24n))

def shr8(+v: U32, h: {U32.is_gt(v, 255) == False{} : Bool}, bh: Len.High(8n, 32n, Field.word(255))) ->
    {U32.shrn(v, 8n) == 0 : U32}:
  match v:
    case U32{+w}:
      %Equal.sym(U32, U32.shrn(U32{w}, 8n), U32{Field.wshr(8n, 32n, w)}, Field.shrn_word(8n, U32{w})) :
        {_ == 0 : U32}
      %Equal.sym(Word(32n), Field.wshr(8n, 32n, w), Word.zero(32n),
        Len.wshr_high(8n, 32n, w, Len.keep(8n, 32n, w, Field.word(255), bh, Len.not_gt_word(U32{w}, 255, h)))) :
        {U32{_} == 0 : U32}
      Len.zero_u32()

def shr8_zero(+v: U32, h: {U32.is_gt(v, 255) == False{} : Bool}) -> {U32.shrn(v, 8n) == 0 : U32}:
  shr8(v, h, bound())

def octet(+v: U32, h: {U32.is_gt(v, 255) == False{} : Bool}) -> {Bytes.b8(v) == v : U32}:
  Read.peel_zero(v, shr8_zero(v, h))
