import Base
import ./f64.bend as F
import ./decimal-bits-proof.bend as Bits
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-reader-cache-bound-proof.bend as Power
import ./decimal-reader-limb-bound-proof.bend as Width
import ./decimal-positive-cut-proof.bend as Cut
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def limit(+base: Nat,+xs: List<&2,U32>,+k: Nat,+floor: Nat,
    width: {U32.to_nat(F.Big.bits(xs)) == 1n+floor : Nat},lo: N.le(L.pow2(floor),Big.value(base,xs)),
    bound: N.lt(Big.value(base,xs),L.pow2(k))) -> N.le(U32.to_nat(F.Big.bits(xs)),k):
  +b = N.lt_of_le_of_lt(L.pow2(floor),Big.value(base,xs),L.pow2(k),lo,bound)
  +rank = Power.exp_strict(floor,k,b)
  %Equal.sym(Nat,U32.to_nat(F.Big.bits(xs)),1n+floor,width) : N.le(_,k)
  N.succ_le_of_lt(floor,k,rank)

def measure(xs: List<&2,U32>,+base: Nat,+cap: Nat,word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},
    pos: N.lt(0n,Big.value(base,xs)),room: N.lt(Bits.total(List.length(&2,U32,xs)),cap),can: Canon.canonical(xs,base)) -> Bits.Bits<base,xs>:
  match xs:
    case Nil{}: Empty.absurd(Bits.Bits<base,Nil{}>,N.lt_irrefl(0n)(pos))
    case Con{+x,+tail}: Bits.bits(x,tail,base,cap,word,radix,room,can)

def length_room(+xs: List<&2,U32>,+base: Nat,+cap: Nat,+n: Nat,radix_pos: N.lt(0n,base),can: Canon.canonical(xs,base),
    mag: N.lt(Big.value(base,xs),Nat.pow(base,n)),cap_ok: N.lt(Bits.total(n),cap)) -> N.lt(Bits.total(List.length(&2,U32,xs)),cap):
  +k = Cut.count(xs)
  +le = Width.below(xs,base,n,radix_pos,can,mag)
  N.lt_of_le_of_lt(Bits.total(k),Bits.total(n),cap,
    N.add_le_add_right(Nat.mul(k,16n),Nat.mul(n,16n),16n,N.mul_le_mul_right(k,n,16n,le)),cap_ok)
