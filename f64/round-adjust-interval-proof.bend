import Base
import ./f64.bend as F
import ./round-rank-proof.bend as R
import ./round-grid-proof.bend as G
import ./round-adjust-rank-proof.bend as A
import ./round-remainder-proof.bend as J
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def below_next(+p: Nat, +w: Nat, +f: Nat, +r: Nat, e: {r == Nat.add(Nat.mul(p,w),f) : Nat}, h: N.lt(f,w)) ->
    N.lt(r,Nat.mul(1n+p,w)):
  %Equal.sym(Nat,r,Nat.add(Nat.mul(p,w),f),e) : N.lt(_,Nat.mul(1n+p,w))
  %Equal.sym(Nat,Nat.mul(1n+p,w),Nat.add(Nat.mul(p,w),w),N.add_comm(w,Nat.mul(p,w))) : N.lt(Nat.add(Nat.mul(p,w),f),_)
  N.add_lt_add_left(f,w,Nat.mul(p,w),h)

def sig_upper(+p: Nat, +w: Nat, +r: Nat, +v: Nat, e: {Nat.add(w,r) == Nat.add(Nat.mul(p,w),v) : Nat},
    h: N.le(r,Nat.mul(1n+p,w))) -> N.le(v,Nat.add(w,w)):
  +m = Nat.mul(p,w)
  +top = Nat.add(w,Nat.mul(1n+p,w))
  +low = Nat.add(w,r)
  +l = Nat.add(m,v)
  +u = Nat.add(w,w)
  +upper = Nat.add(m,u)
  +er = N.add_assoc(w,w,m)
  +et = Equal.trans(Nat,top,Nat.add(u,m),upper,Equal.sym(Nat,Nat.add(u,m),top,er),N.add_comm(u,m))
  +le = N.add_le_add_left(r,Nat.mul(1n+p,w),w,h)
  +e1 : N.le(low,upper) = (%et : N.le(low,_); le)
  +e2 : N.le(l,upper) = (%e : N.le(_,upper); e1)
  G.left_cancel(m,v,u,e2)

def sig_lower(+w: Nat, +f: Nat, +u: Nat, +v: Nat, e: {v == Nat.add(Nat.add(w,f),u) : Nat}) -> N.le(w,v):
  %Equal.sym(Nat,v,Nat.add(Nat.add(w,f),u),e) : N.le(w,_)
  N.le_trans(w,Nat.add(w,f),Nat.add(Nat.add(w,f),u),N.le_add_right(w,f),N.le_add_right(Nat.add(w,f),u))

def upper_at(+w: Nat, +f: Nat, +p: Nat, +r: Nat, +u: Nat, +v: Nat, raw: {v == Nat.add(Nat.add(w,f),u) : Nat},
    cut: {r == Nat.add(Nat.mul(p,w),f) : Nat}, h: N.le(Nat.add(r,u),Nat.mul(1n+p,w))) -> N.le(v,Nat.add(w,w)):
  +from = Nat.add(w,r)
  +m = Nat.mul(p,w)
  +s = Nat.add(w,f)
  +e = A.balance(p,w,f,s,r,cut,{==})
  +l = Equal.trans(Nat,Nat.add(w,Nat.add(r,u)),Nat.add(from,u),Nat.add(Nat.add(m,s),u),
    Equal.sym(Nat,Nat.add(from,u),Nat.add(w,Nat.add(r,u)),N.add_assoc(w,r,u)),
    Equal.cong(Nat,Nat,x => Nat.add(x,u),from,Nat.add(m,s),e))
  +re = Equal.trans(Nat,Nat.add(Nat.add(m,s),u),Nat.add(m,Nat.add(s,u)),Nat.add(m,v),N.add_assoc(m,s,u),
    Equal.cong(Nat,Nat,x => Nat.add(m,x),Nat.add(s,u),v,Equal.sym(Nat,v,Nat.add(s,u),raw)))
  sig_upper(p,w,Nat.add(r,u),v,Equal.trans(Nat,Nat.add(w,Nat.add(r,u)),Nat.add(Nat.add(m,s),u),Nat.add(m,v),l,re),h)
