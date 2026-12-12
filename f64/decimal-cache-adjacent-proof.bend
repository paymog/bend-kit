import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-envelope-proof.bend as Order
import bend-mathlib@0.8.0.0/nat.bend as N

type Range<-d: Nat,-n: Nat,-lo: Nat,-hi: Nat> is Data:
  Range{lower: N.le(Nat.mul(lo,d),n),upper: N.le(n,Nat.mul(hi,d))}

def mix(+a: Nat,+d: Nat,+k: Nat) -> {Nat.mul(Nat.mul(a,k),d) == Nat.mul(a,Nat.mul(d,k)) : Nat}:
  Equal.trans(Nat,Nat.mul(Nat.mul(a,k),d),Nat.mul(Nat.mul(a,d),k),Nat.mul(a,Nat.mul(d,k)),
    Big.product_order(a,k,d),N.mul_assoc(a,d,k))

def lift(+a: Nat,+b: Nat,+d: Nat,+p: Nat,+q: Nat,le: N.le(Nat.mul(a,p),Nat.mul(b,q))) ->
    N.le(Nat.mul(a,Nat.mul(d,p)),Nat.mul(b,Nat.mul(d,q))):
  %mix(a,d,p) : N.le(_,Nat.mul(b,Nat.mul(d,q)))
  %mix(b,d,q) : N.le(Nat.mul(Nat.mul(a,p),d),_)
  N.mul_le_mul_right(Nat.mul(a,p),Nat.mul(b,q),d,le)

def up(+d: Nat,+n: Nat,+step: Nat,+lo: Nat,+hi: Nat,+lo2: Nat,+hi2: Nat,
    lower: N.le(Nat.mul(lo2,step),Nat.mul(lo,10n)),upper: N.le(Nat.mul(hi,10n),Nat.mul(hi2,step)),
    old: Range<d,n,lo,hi>) -> Range<Nat.mul(d,step),Nat.mul(n,10n),lo2,hi2>:
  Range{l,h} = old
  +D = Nat.mul(d,step)
  +v = Nat.mul(n,10n)
  +u = Nat.mul(Nat.mul(lo,d),10n)
  +w = Nat.mul(Nat.mul(hi,d),10n)
  Range{N.le_trans(Nat.mul(lo2,D),u,v,
    (%Equal.sym(Nat,u,Nat.mul(lo,Nat.mul(d,10n)),N.mul_assoc(lo,d,10n)) : N.le(Nat.mul(lo2,D),_); lift(lo2,lo,d,step,10n,lower)),
    N.mul_le_mul_right(Nat.mul(lo,d),n,10n,l)),
    N.le_trans(v,w,Nat.mul(hi2,D),N.mul_le_mul_right(n,Nat.mul(hi,d),10n,h),
      (%Equal.sym(Nat,w,Nat.mul(hi,Nat.mul(d,10n)),N.mul_assoc(hi,d,10n)) : N.le(_,Nat.mul(hi2,D)); lift(hi,hi2,d,10n,step,upper)))}

def cancel10(+a: Nat,+b: Nat,h: N.le(Nat.mul(a,10n),Nat.mul(b,10n))) -> N.le(a,b):
  Order.cancel(a,b,10n,0n,{==},
    (%Equal.sym(Nat,Nat.add(Nat.mul(a,10n),0n),Nat.mul(a,10n),N.add_zero(Nat.mul(a,10n))) : N.le(_,Nat.add(Nat.mul(b,10n),0n));
     %Equal.sym(Nat,Nat.add(Nat.mul(b,10n),0n),Nat.mul(b,10n),N.add_zero(Nat.mul(b,10n))) : N.le(Nat.mul(a,10n),_); h))

def down(+d: Nat,+n: Nat,+step: Nat,+lo: Nat,+hi: Nat,+lo2: Nat,+hi2: Nat,
    lower: N.le(Nat.mul(lo2,10n),Nat.mul(lo,step)),upper: N.le(Nat.mul(hi,step),Nat.mul(hi2,10n)),
    old: Range<Nat.mul(d,step),Nat.mul(n,10n),lo,hi>) -> Range<d,n,lo2,hi2>:
  Range{l,h} = old
  +D = Nat.mul(d,step)
  +v = Nat.mul(n,10n)
  +u = Nat.mul(lo2,d)
  +w = Nat.mul(hi2,d)
  Range{cancel10(u,n,N.le_trans(Nat.mul(u,10n),Nat.mul(lo,D),v,
    (%Equal.sym(Nat,Nat.mul(u,10n),Nat.mul(lo2,Nat.mul(d,10n)),N.mul_assoc(lo2,d,10n)) : N.le(_,Nat.mul(lo,D)); lift(lo2,lo,d,10n,step,lower)),l)),
    cancel10(n,w,N.le_trans(v,Nat.mul(hi,D),Nat.mul(w,10n),h,
      (%Equal.sym(Nat,Nat.mul(w,10n),Nat.mul(hi2,Nat.mul(d,10n)),N.mul_assoc(hi2,d,10n)) : N.le(Nat.mul(hi,D),_); lift(hi,hi2,d,step,10n,upper))))}
