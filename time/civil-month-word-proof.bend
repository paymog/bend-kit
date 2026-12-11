import Base
import ./civil-word-proof.bend as W
import ./civil-quotient-proof.bend as Q
import ./civil-year-proof.bend as Y
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled2(+w: U32,+factor: U32,+n: Nat,+scale: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},ew: {U32.to_nat(w) == n : Nat},ef: {U32.to_nat(factor) == scale : Nat},
  mulfit: N.lt(Nat.mul(scale,n),cap),addfit: N.lt(Nat.add(Nat.mul(scale,n),2n),cap)) ->
  {U32.to_nat(U32.add(U32.mul(factor,w),2)) == Nat.add(Nat.mul(n,scale),2n) : Nat}:
  +a = Nat.mul(scale,n)
  +b = Nat.mul(n,scale)
  +word = U32.mul(factor,w)
  Equal.trans(Nat,U32.to_nat(U32.add(word,2)),Nat.add(a,2n),Nat.add(b,2n),
    W.add(word,2,a,2n,cap,ec,W.mul(factor,w,scale,n,cap,ec,ef,ew,mulfit),{==},addfit),Y.add.left(2n,a,b,N.mul_comm(scale,n)))

def start(+w: U32,+m: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},ew: {U32.to_nat(w) == m : Nat},
  mulfit: N.lt(Nat.mul(153n,m),cap),addfit: N.lt(Nat.add(Nat.mul(153n,m),2n),cap)) ->
  {U32.to_nat(((153 * w + 2) / 5 : U32)) == Q.start(m) : Nat}:
  +a = (153 * w + 2 : U32)
  +b = Nat.add(Nat.mul(m,153n),2n)
  W.div(a,5,b,5n,scaled2(w,153,m,153n,cap,ec,ew,{==},mulfit,addfit),{==},{==})

def month(+w: U32,+d: Nat,+cap: Nat,ec: {cap == L.pow2(32n) : Nat},ew: {U32.to_nat(w) == d : Nat},
  mulfit: N.lt(Nat.mul(5n,d),cap),addfit: N.lt(Nat.add(Nat.mul(5n,d),2n),cap)) ->
  {U32.to_nat(((5 * w + 2) / 153 : U32)) == Q.index(d) : Nat}:
  +a = (5 * w + 2 : U32)
  +b = Nat.add(Nat.mul(d,5n),2n)
  W.div(a,153,b,153n,scaled2(w,5,d,5n,cap,ec,ew,{==},mulfit,addfit),{==},{==})

def day(+doy: U32,+mp: U32,+m: Nat,+d: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},ed: {U32.to_nat(doy) == Nat.add(Q.start(m),d) : Nat},
  em: {U32.to_nat(mp) == m : Nat},mulfit: N.lt(Nat.mul(153n,m),cap),addfit: N.lt(Nat.add(Nat.mul(153n,m),2n),cap),dayfit: N.lt(Nat.add(d,1n),cap)) ->
  {U32.to_nat((doy - (153 * mp + 2) / 5 + 1 : U32)) == Nat.add(d,1n) : Nat}:
  +b = Q.start(m)
  +z = Nat.add(b,d)
  +r = Nat.sub(z,b)
  +lo = ((153 * mp + 2) / 5 : U32)
  +w = U32.sub(doy,lo)
  +p = W.sub(doy,lo,z,b,ed,start(mp,m,cap,ec,em,mulfit,addfit),N.le_add_right(b,d))
  W.add(w,1,d,1n,cap,ec,Equal.trans(Nat,U32.to_nat(w),r,d,p,N.add_sub_cancel_left(b,d)),{==},dayfit)
