import Base
import ./add-limbs-proof.bend as Add
import bend-mathlib@0.8.0.0/nat.bend as N

def le.quot(+q: Nat,+x: Nat,b: Nat,pos: N.lt(0n,b),h: N.le(Nat.mul(q,b),x)) -> N.le(q,Nat.div(x,b)):
  match b:
    case 0n: Empty.absurd(N.le(q,Nat.div(x,0n)),N.lt_zero(0n)(pos))
    case 1n+p:
      %Equal.sym(Bool,Nat.is_le(q,Nat.div(x,1n+p)),Nat.is_le(Nat.mul(q,1n+p),x),N.le_div_iff_mul_le(q,x,p)) : {_ == True{} : Bool}
      h

def lower(+q: Nat,+u: Nat,+x: Nat,+v: Nat,+p: Nat,+lo: Nat,
  hv: N.lt(0n,v),hp: N.lt(0n,p),hq: N.le(Nat.mul(q,Nat.add(Nat.mul(v,p),lo)),x),hx: N.lt(x,Nat.mul(1n+u,p))) ->
  N.le(q,Nat.div(u,v)):
  +vp = Nat.mul(v,p)
  +vv = Nat.add(vp,lo)
  +qv = Nat.mul(q,v)
  +n = Nat.mul(qv,p)
  +m = Nat.mul(q,vp)
  +t = Nat.mul(1n+u,p)
  +le = N.le_trans(m,Nat.mul(q,vv),x,N.mul_le_mul_left(vp,vv,q,N.le_add_right(vp,lo)),hq)
  +exact = Add.le.rewrite(m,n,x,Equal.sym(Nat,n,m,N.mul_assoc(q,v,p)),le)
  +small = N.lt_of_le_of_lt(n,x,t,exact,hx)
  +qd = N.lt_of_mul_lt_mul_right(qv,1n+u,p,small)
  le.quot(q,u,v,hv,N.le_of_lt_succ(qv,u,qd))

def upper(+q: Nat,+u: Nat,+x: Nat,+v: Nat,+p: Nat,+lo: Nat,
  half: N.le(1n+q,Nat.mul(2n,v)),+low: N.lt(lo,p),
  hu: N.le(Nat.mul(u,p),x),hx: N.lt(x,Nat.mul(1n+q,Nat.add(Nat.mul(v,p),lo)))) ->
  N.lt(Nat.div(u,v),3n+q):
  +j : Nat = 1n+q
  +vp = Nat.mul(v,p)
  +total = Nat.mul(j,Nat.add(vp,lo))
  +l = Nat.mul(j,vp)
  +z = Nat.mul(j,lo)
  +long = Nat.mul(j,p)
  +bound = Nat.mul(3n+q,v)
  +up = Nat.mul(bound,p)
  +off = Nat.mul(Nat.mul(2n,v),p)
  +el = N.mul_add(j,vp,lo)
  +short = N.lt_of_lt_of_le(z,Nat.add(p,Nat.mul(q,lo)),long,
    N.add_lt_add_right(lo,p,Nat.mul(q,lo),low),
    N.add_le_add_left(Nat.mul(q,lo),Nat.mul(q,p),p,N.mul_le_mul_left(lo,p,q,N.le_of_lt(lo,p,low))))
  +le = N.mul_le_mul_right(j,Nat.mul(2n,v),p,half)
  +low_hi = N.lt_of_lt_of_le(z,long,off,short,le)
  +row = N.add_lt_add_left(z,off,l,low_hi)
  +n = Nat.mul(u,p)
  +mid = Nat.add(l,off)
  +jv = Nat.mul(j,v)
  +dv = Nat.mul(2n,v)
  +s = Nat.add(jv,dv)
  +w = Nat.mul(Nat.add(j,2n),v)
  +same = Equal.trans(Nat,s,w,bound,Equal.sym(Nat,w,s,N.add_mul(j,2n,v)),
    Equal.cong(Nat,Nat,k => Nat.mul(k,v),Nat.add(j,2n),3n+q,N.add_comm(j,2n)))
  +extra = Equal.trans(Nat,mid,Nat.add(Nat.mul(jv,p),off),up,
    Equal.cong(Nat,Nat,k => Nat.add(k,off),l,Nat.mul(jv,p),Equal.sym(Nat,Nat.mul(jv,p),l,N.mul_assoc(j,v,p))),
    Equal.trans(Nat,Nat.add(Nat.mul(jv,p),off),Nat.mul(s,p),up,
      Equal.sym(Nat,Nat.mul(s,p),Nat.add(Nat.mul(jv,p),off),N.add_mul(jv,dv,p)),
      Equal.cong(Nat,Nat,k => Nat.mul(k,p),s,bound,same)))
  +row2 : N.lt(total,mid) = (%Equal.sym(Nat,total,Nat.add(l,z),el) : N.lt(_,mid); row)
  +total_lt : N.lt(total,up) = (%extra : N.lt(total,_); row2)
  +word = N.lt_of_mul_lt_mul_right(u,bound,p,N.lt_of_le_of_lt(n,x,up,hu,N.lt_trans(x,total,up,hx,total_lt)))
  N.lt_of_mul_lt_mul_right(Nat.div(u,v),3n+q,v,N.lt_of_le_of_lt(Nat.mul(Nat.div(u,v),v),u,bound,N.div_mul_le_self(u,v),word))
