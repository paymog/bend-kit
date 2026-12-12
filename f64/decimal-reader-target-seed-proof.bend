import Base
import ./f64.bend as F
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-reader-target-bits-proof.bend as Bits
import ./round-increment-proof.bend as Inc
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-right-midpoint-proof.bend as Cell
import ./decimal-reader-asymmetric-grid-proof.bend as Asym
import ./decimal-print-scale-proof.bend as Sc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def actual(+radix: Nat,+h: U32,+l: U32,+be: U32,+t: U32) -> Sc.Ratio:
  Print.seed(radix,Packed.coeff(h,l),be,t)

def shifted(+radix: Nat,+base: Nat,+h: U32,+l: U32,+be: U32,+t: U32,+m: Nat,+C: Nat,+D: Nat,
    w: {L.pow2(32n) == base : Nat},fit: N.le(U32.to_nat(be),2046n),tf: N.le(U32.to_nat(t),1n),
    rank: {Big.value(radix,Packed.coeff(h,l)) == m : Nat},
    in_cell: Mid.rational_at(Packed.parity(l),actual(radix,h,l,be,t),C,D)) ->
    Mid.rational_at(Packed.parity(l),Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t)),C,D):
  Seed.inside(actual(radix,h,l,be,t),Packed.parity(l),m,C,D,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t),
    Seed.native(radix,Packed.coeff(h,l),be,t,m,rank,Shift.exact(be,t,base,w,fit,tf)),in_cell)

def seed_rank(+radix: Nat,+base: Nat,+h: U32,+l: U32,+sh: U32,
    r: {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{Fields.high(h),l}) : Nat},eq: {Fields.high(h) == sh : U32}) ->
    {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{sh,l}) : Nat}:
  Equal.trans(Nat,Big.value(radix,Packed.coeff(h,l)),Inc.decode(base,F.W2{Fields.high(h),l}),Inc.decode(base,F.W2{sh,l}),r,
    Equal.cong(U32,Nat,x => Inc.decode(base,F.W2{x,l}),Fields.high(h),sh,eq))

def sym(+base: Nat,+head: U32,+l: U32,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    +ev: {Grid.even(base,F.W2{head,l}) == Packed.parity(l) : Bool},
    p: Mid.rational_at(Packed.parity(l),Seed.model(m,a,Nat.add(q,0n),0n),C,D)) ->
    Cell.NormalCell(Grid.even(base,F.W2{head,l}),m,C,D,a,q):
  %Equal.sym(Bool,Grid.even(base,F.W2{head,l}),Packed.parity(l),ev) : Cell.NormalCell(_,m,C,D,a,q)
  Seed.regular(Packed.parity(l),m,C,D,a,q,
    (%N.add_zero(q) : Mid.rational_at(Packed.parity(l),Seed.model(m,a,_,0n),C,D); p))

def asym(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    p: Mid.rational_at(True{},Seed.model(m,a,Nat.add(q,1n),1n),C,D)) -> Asym.Asymmetric(m,C,D,a,Nat.add(q,1n)):
  Seed.asymmetric(m,C,D,a,Nat.add(q,1n),p)

def center(+be: U32,+rank: Nat,e: {U32.to_nat(be) == rank : Nat},split: Offset.Offset<be,1075,U32.is_ge(be,1075)>) ->
    {Nat.add(Offset.plus(be,1075),1075n) == Nat.add(rank,Offset.minus(be,1075)) : Nat}:
  Offset.Offset{eq,p,n} = split
  +q = Offset.minus(be,1075)
  +be0 = U32.to_nat(be)
  Equal.trans(Nat,Nat.add(Offset.plus(be,1075),1075n),Nat.add(q,be0),Nat.add(rank,q),eq,
    Equal.trans(Nat,Nat.add(q,be0),Nat.add(be0,q),Nat.add(rank,q),N.add_comm(q,be0),Equal.cong(Nat,Nat,x => Nat.add(x,q),be0,rank,e)))
