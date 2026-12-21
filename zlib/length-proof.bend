import Base
import ./zlib.bend as Z
import ./huff-proof.bend as H
import ../regex/capture-capacity-proof.bend as Cap
import bend-mathlib@0.8.0.0/nat.bend as MNat

def exclude(q: Nat, +n: Nat, part: {Nat.add(Nat.mul(q, 256n), 2n) == n : Nat}, lo: MNat.le(3n, n), hi: MNat.lt(n, 258n)) -> Empty:
  match q:
    case 0n:
      H.false_true(%Equal.sym(Nat, 2n, n, part) : MNat.le(3n, _); lo)
    case 1n++p:
      +a = Nat.mul(p, 256n)
      +ge : MNat.le(258n, n) = (
        %part : MNat.le(258n, _)
        %MNat.add_comm(2n, Nat.mul(1n+p, 256n)) : MNat.le(258n, _)
        MNat.le_add_right(258n, a))
      MNat.lt_irrefl(258n)(MNat.lt_of_le_of_lt(258n, n, 258n, ge, hi))

def Ordinary(+v: U32) -> Data:
  {Z.cx.length(v) == Z.cx.length.small(U32.is_le(v, 10), v) : Z.Cx}

def impossible(+v: U32, lo: MNat.le(3n, U32.to_nat(v)), hi: MNat.lt(U32.to_nat(v), 258n), low: {Cap.remainder(v, 8n) == 2n : Nat}) -> Ordinary(v):
  +q = U32.to_nat(U32.shrn(v, 8n))
  Empty.absurd(Ordinary(v), exclude(q, U32.to_nat(v), (%low : {Nat.add(Nat.mul(q, 256n), _) == U32.to_nat(v) : Nat}; Cap.quotient(v, 8n)), lo, hi))

# The literal match on 258 reads the low bits first. Only 2 and 258 share its low byte in 0..258.
def dispatch(+v: U32, lo: MNat.le(3n, U32.to_nat(v)), hi: MNat.lt(U32.to_nat(v), 258n)) -> Ordinary(v):
  match v:
    case U32{WCon{True{}, t}}: {==}
    case U32{WCon{False{}, WCon{False{}, t}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{True{}, t}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, t}}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}: {==}
    case U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, +t}}}}}}}}}:
      impossible(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, t}}}}}}}}}, lo, hi, {==})
