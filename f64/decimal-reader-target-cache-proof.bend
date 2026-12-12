import Base
import ./f64.bend as F
import ./decimal-reader-target-seed-proof.bend as Proof
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-reader-target-radix-proof.bend as Radix
import ./decimal-reader-target-regular-proof.bend as R
import ./decimal-reader-target-bits-proof.bend as Bits
import ./decimal-reader-round-cell-proof.bend as Round
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-shifts-proof.bend as Shift
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-limb-proof.bend as Big
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def adj_fit(b: Bool) -> N.le(U32.to_nat(F.u01(b)),1n):
  match b:
    case True{}: {==}
    case False{}: {==}

def center(+m: Nat,+j: Nat) -> {Nat.mul(m,L.pow2(Nat.add(j,1n))) == Nat.mul(Nat.double(m),L.pow2(j)) : Nat}:
  +p = L.pow2(j)
  +b = Nat.mul(p,2n)
  +r = L.pow2(Nat.add(j,1n))
  +q = Nat.mul(Nat.mul(m,2n),p)
  Equal.trans(Nat,Nat.mul(m,r),Nat.mul(m,b),Nat.mul(Nat.double(m),p),
    Equal.cong(Nat,Nat,t => Nat.mul(m,t),r,b,Field.pow2_add(j,1n)),
    Equal.trans(Nat,Nat.mul(m,b),q,Nat.mul(Nat.double(m),p),
      Equal.trans(Nat,Nat.mul(m,b),Nat.mul(Nat.mul(m,p),2n),q,
        Equal.sym(Nat,Nat.mul(Nat.mul(m,p),2n),Nat.mul(m,b),N.mul_assoc(m,p,2n)),
        Equal.sym(Nat,q,Nat.mul(Nat.mul(m,p),2n),Big.product_order(m,2n,p))),
      Equal.cong(Nat,Nat,t => Nat.mul(t,p),Nat.mul(m,2n),Nat.double(m),
        Equal.trans(Nat,Nat.mul(m,2n),Nat.mul(2n,m),Nat.double(m),N.mul_comm(m,2n),Round.twice(m)))))

def from_rank(+m: Nat,+q: Nat,+maximum: Nat,rank: {m == q : Nat},fit: N.lt(q,maximum)) -> N.lt(m,maximum):
  %Equal.sym(Nat,m,q,rank) : N.lt(_,maximum)
  fit

type Model<-base: Nat,-h: U32,-l: U32> is Data:
  Baked{rank: Nat,up: Nat,down: Nat,adj: Nat,room: N.lt(rank,L.pow2(53n)),
    exact: {Proof.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)) == Seed.model(rank,up,down,adj) : Sc.Ratio}}

def checked(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,
    cfg: Radix.Radix<base,cap,half,lim>,facts: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) -> Model<base,h,l>:
  Radix.Radix{+word,rw,square,rp,bp,twice,limit,lim_rank,space,carry} = cfg
  Fields.FieldProof{high_fit,bound,unused} = facts
  +be = Fields.biased(h)
  +w = Fields.high(h)
  +t = Packed.adjust(h,l)
  +m = Big.value(base,Packed.coeff(h,l))
  +a = Offset.plus(be,1075)
  +u = U32.to_nat(t)
  +q = Nat.add(Offset.minus(be,1075),u)
  +rank = Bits.value(cap,base,h,l,rw,word,square,rp)
  Baked{m,a,q,u,from_rank(m,Inc.decode(cap,F.W2{w,l}),L.pow2(53n),rank,
    Packed.lt_top(Inc.decode(cap,F.W2{w,l}),Nat.double(L.pow2(52n)),L.pow2(53n),Packed.power_double(52n),
      R.room(cap,w,l,lim,Nat.double(L.pow2(52n)),word,(%limit : N.lt(U32.to_nat(w),_); high_fit),carry))),
    Seed.native(base,Packed.coeff(h,l),be,t,m,{==},Shift.exact(be,t,cap,word,bound,adj_fit(Fields.near(h,l))))}

def exact(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,
    cfg: Radix.Radix<base,cap,half,lim>,finite: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool}) -> Model<base,h,l>:
  checked(base,cap,half,lim,h,l,cfg,Fields.exact(h,finite))
