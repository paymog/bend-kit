import Base
import ../bits/field-proof.bend as Field
import ../json/scan-proof.bend as Scan
import ../json/value-model.bend as Model
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mask(c: U32) -> N.lt(U32.to_nat(Bytes.b8(c)),256n):
  match c:
    case U32{+w}:
      +a = Word.and(32n,w,Field.low_mask(32n,8n))
      +b = Field.low(32n,8n,w)
      %Equal.sym(Word(32n),a,b,Field.and_low_mask(32n,8n,w)) : N.lt(U32.to_nat(U32{_}),256n)
      %Equal.sym(Nat,Word.to_nat(32n,b),U32.to_nat(U32{b}),L.u32_to_nat_word(b)) : N.lt(_,256n)
      Field.low_lt(32n,8n,w)

def head(xs: List<&2,U32>,octets: Model.octets(xs)) -> N.lt(U32.to_nat(Scan.first(xs)),512n):
  match xs:
    case Nil{}: {==}
    case Con{+c,t}:
      (same,rest) = octets
      +small : N.lt(U32.to_nat(c),256n) = (%same : N.lt(U32.to_nat(_),256n); mask(c))
      N.lt_trans(U32.to_nat(c),256n,512n,small,{==})
