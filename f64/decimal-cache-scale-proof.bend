import Base
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def den(+d: Nat,+e: Nat) -> Nat:
  Nat.mul(L.pow2(e),d)

def num(+n: Nat,+i: Nat) -> Nat:
  Nat.mul(Nat.pow(10n,i),n)

def den_next(+d: Nat,+e: Nat,+k: Nat) -> {den(d,Nat.add(e,k)) == Nat.mul(den(d,e),L.pow2(k)) : Nat}:
  +u = L.pow2(e)
  +v = L.pow2(k)
  %Equal.sym(Nat,L.pow2(Nat.add(e,k)),Nat.mul(u,v),Field.pow2_add(e,k)) : {Nat.mul(_,d) == Nat.mul(den(d,e),v) : Nat}
  Big.product_order(u,v,d)

def num_next(+n: Nat,+i: Nat) -> {num(n,1n+i) == Nat.mul(num(n,i),10n) : Nat}:
  +p = Nat.pow(10n,i)
  +a = Nat.mul(10n,p)
  +b = Nat.mul(p,10n)
  Equal.trans(Nat,Nat.mul(a,n),Nat.mul(b,n),Nat.mul(num(n,i),10n),
    Equal.cong(Nat,Nat,z => Nat.mul(z,n),a,b,N.mul_comm(10n,p)),Big.product_order(p,10n,n))

def up(+d: Nat,+n: Nat,+i: Nat,+e: Nat,+f: Nat,+k: Nat,+l: Nat,+h: Nat,+lo: Nat,+hi: Nat,
    step: {Nat.add(e,k) == f : Nat},lower: N.le(Nat.mul(lo,L.pow2(k)),Nat.mul(l,10n)),upper: N.le(Nat.mul(h,10n),Nat.mul(hi,L.pow2(k))),
    old: A.Range<den(d,e),num(n,i),l,h>) -> A.Range<den(d,f),num(n,1n+i),lo,hi>:
  %step : A.Range<den(d,_),num(n,1n+i),lo,hi>
  %Equal.sym(Nat,den(d,Nat.add(e,k)),Nat.mul(den(d,e),L.pow2(k)),den_next(d,e,k)) : A.Range<_,num(n,1n+i),lo,hi>
  %Equal.sym(Nat,num(n,1n+i),Nat.mul(num(n,i),10n),num_next(n,i)) : A.Range<Nat.mul(den(d,e),L.pow2(k)),_,lo,hi>
  A.up(den(d,e),num(n,i),L.pow2(k),l,h,lo,hi,lower,upper,old)

def down(+d: Nat,+n: Nat,+i: Nat,+e: Nat,+f: Nat,+k: Nat,+l: Nat,+h: Nat,+lo: Nat,+hi: Nat,
    step: {Nat.add(f,k) == e : Nat},lower: N.le(Nat.mul(lo,10n),Nat.mul(l,L.pow2(k))),upper: N.le(Nat.mul(h,L.pow2(k)),Nat.mul(hi,10n)),
    old: A.Range<den(d,e),num(n,1n+i),l,h>) -> A.Range<den(d,f),num(n,i),lo,hi>:
  +u = Nat.mul(den(d,f),L.pow2(k))
  +v = Nat.mul(num(n,i),10n)
  +exp = Equal.trans(Nat,den(d,e),den(d,Nat.add(f,k)),u,
    Equal.cong(Nat,Nat,t => den(d,t),e,Nat.add(f,k),Equal.sym(Nat,Nat.add(f,k),e,step)),den_next(d,f,k))
  A.down(den(d,f),num(n,i),L.pow2(k),l,h,lo,hi,lower,upper,
    (%exp : A.Range<_,v,l,h>; %num_next(n,i) : A.Range<den(d,e),_,l,h>; old))
