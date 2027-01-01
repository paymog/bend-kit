import Base
import ./civil-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word(+q: U32,+r: U32,+b: U32) -> U32:
  U32.add(U32.mul(q,b),r)

def natural(+q: Nat,+r: Nat,+b: Nat) -> Nat:
  Nat.add(Nat.mul(q,b),r)

def bound(+q: Nat,+r: Nat,+b: Nat,+top: Nat,hq: N.lt(q,top),hr: N.lt(r,b)) ->
  N.lt(natural(q,r,b),Nat.mul(top,b)):
  +p = Nat.mul(q,b)
  +j = Nat.mul(1n+q,b)
  +l : N.lt(natural(q,r,b),j) =
    (%N.succ_mul_sym(q,b) : N.lt(natural(q,r,b),_); N.add_lt_add_left(r,b,p,hr))
  N.lt_of_lt_of_le(natural(q,r,b),j,Nat.mul(top,b),l,N.mul_le_mul_right(1n+q,top,b,N.succ_le_of_lt(q,top,hq)))

def value(+q: U32,+r: U32,+b: U32,+qn: Nat,+rn: Nat,+bn: Nat,+cap: Nat,+ec: {cap == L.pow2(32n) : Nat},
  eq: {U32.to_nat(q) == qn : Nat},er: {U32.to_nat(r) == rn : Nat},eb: {U32.to_nat(b) == bn : Nat},
  +fit: N.lt(natural(qn,rn,bn),cap)) -> {U32.to_nat(word(q,r,b)) == natural(qn,rn,bn) : Nat}:
  +p = Nat.mul(qn,bn)
  +em = W.mul(q,b,qn,bn,cap,ec,eq,eb,N.lt_of_le_of_lt(p,natural(qn,rn,bn),cap,N.le_add_right(p,rn),fit))
  W.add(U32.mul(q,b),r,p,rn,cap,ec,em,er,fit)

type Split<-x: U32,-q: U32,-r: U32,-b: U32> is Data:
  Split{quotient: {U32.div(x,b) == q : U32},remainder: {U32.mod(x,b) == r : U32}}

def split(+x: U32,+q: U32,+r: U32,+b: U32,+a: Nat,+c: Nat,+d: Nat,+p: Nat,
  +ex: {U32.to_nat(x) == a : Nat},+eq: {U32.to_nat(q) == c : Nat},+er: {U32.to_nat(r) == d : Nat},+ep: {U32.to_nat(b) == p : Nat},
  +en: {natural(c,d,p) == a : Nat},+hb: N.lt(0n,p),+hr: N.lt(d,p)) -> Split<x,q,r,b>:
  +qd = U32.div(x,b)
  +rd = U32.mod(x,b)
  +qq = Nat.div(a,p)
  +rr = Nat.mod(a,p)
  Split{L.u32_to_nat_inj(qd,q,Equal.trans(Nat,U32.to_nat(qd),qq,U32.to_nat(q),W.div(x,b,a,p,ex,ep,hb),
      Equal.trans(Nat,qq,c,U32.to_nat(q),Equal.sym(Nat,c,qq,L.div_unique(p,c,d,a,hb,hr,en)),Equal.sym(Nat,U32.to_nat(q),c,eq)))),
    L.u32_to_nat_inj(rd,r,Equal.trans(Nat,U32.to_nat(rd),rr,U32.to_nat(r),W.mod(x,b,a,p,ex,ep,hb),
      Equal.trans(Nat,rr,d,U32.to_nat(r),Equal.sym(Nat,d,rr,L.mod_unique(c,d,a,p,hr,en)),Equal.sym(Nat,U32.to_nat(r),d,er))))}
