import Base
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def twice(+q: Nat,+d: Nat) -> {Nat.mul(q,Nat.mul(2n,d)) == Nat.mul(Nat.mul(q,d),2n) : Nat}:
  +r = Nat.mul(q,Nat.mul(d,2n))
  Equal.trans(Nat,Nat.mul(q,Nat.mul(2n,d)),r,Nat.mul(Nat.mul(q,d),2n),
    Equal.cong(Nat,Nat,j => Nat.mul(q,j),Nat.mul(2n,d),Nat.mul(d,2n),N.mul_comm(2n,d)),Equal.sym(Nat,Nat.mul(Nat.mul(q,d),2n),r,N.mul_assoc(q,d,2n)))

def bracket(+a: Nat,+b: Nat,+q: Nat,+d: Nat,+n: Nat,+r: Nat,+rank: {D.push(Nat.mul(2n,d),q,r) == n : Nat},
    r_fit: N.lt(r,Nat.mul(2n,d)),left: N.lt(Nat.mul(a,2n),n),right: N.lt(n,Nat.mul(b,2n))) ->
    N.lt(Nat.mul(q,d),b) & N.lt(a,Nat.mul(1n+q,d)):
  +den = Nat.mul(2n,d)
  +p = Nat.mul(q,den)
  +m = Nat.mul(1n+q,den)
  +n0 = D.push(den,q,r)
  +u = Nat.mul(Nat.mul(q,d),2n)
  +v = Nat.mul(Nat.mul(1n+q,d),2n)
  +nlo = Cell.le_right_at(p,n0,n,rank,N.le_add_right(p,r))
  +nhi = D.lt_at(n,n0,m,Equal.sym(Nat,n0,n,rank),Rem.rem_lt(den,q,r,1n+q,N.lt_succ_self(q),r_fit))
  +bound_lo = D.lt_at(u,p,Nat.mul(b,2n),Equal.sym(Nat,p,u,twice(q,d)),N.lt_of_le_of_lt(p,n,Nat.mul(b,2n),nlo,right))
  +bound_hi = Floor.lt_right_at(Nat.mul(a,2n),m,v,twice(1n+q,d),N.lt_trans(Nat.mul(a,2n),n,m,left,nhi))
  (N.lt_of_mul_lt_mul_right(Nat.mul(q,d),b,2n,bound_lo),N.lt_of_mul_lt_mul_right(a,Nat.mul(1n+q,d),2n,bound_hi))

def midpoint(+q: Nat,+d: Nat) -> {D.push(Nat.mul(2n,d),q,d) == Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d)) : Nat}:
  +v = Nat.mul(q,d)
  +p = Nat.mul(q,Nat.mul(2n,d))
  +u = Nat.add(v,v)
  +sum = Nat.add(v,Nat.add(d,v))
  +rank = Equal.trans(Nat,p,Nat.mul(v,2n),u,twice(q,d),
    Equal.trans(Nat,Nat.mul(v,2n),Nat.mul(2n,v),u,N.mul_comm(v,2n),
      Equal.cong(Nat,Nat,j => Nat.add(v,j),Nat.mul(1n,v),v,N.one_mul(v))))
  Equal.trans(Nat,Nat.add(p,d),Nat.add(u,d),sum,
    Equal.cong(Nat,Nat,j => Nat.add(j,d),p,u,rank),
    Equal.trans(Nat,Nat.add(u,d),Nat.add(v,Nat.add(v,d)),sum,N.add_assoc(v,v,d),
      Equal.cong(Nat,Nat,j => Nat.add(v,j),Nat.add(v,d),Nat.add(d,v),N.add_comm(v,d))))

def compare(up: Bool,+q: Nat,+d: Nat,+r: Nat,side: Sym.Side(up,r,d)) -> Sym.Side(up,D.push(Nat.mul(2n,d),q,r),D.push(Nat.mul(2n,d),q,d)):
  match up:
    case True{}: N.add_le_add_left(d,r,Nat.mul(q,Nat.mul(2n,d)),side)
    case False{}: N.add_le_add_left(r,d,Nat.mul(q,Nat.mul(2n,d)),side)

def symmetric(+up: Bool,+a: Nat,+b: Nat,+q: Nat,+d: Nat,+n: Nat,+r: Nat,
    rank: {D.push(Nat.mul(2n,d),q,r) == n : Nat},sum: {Nat.add(a,b) == n : Nat},side: Sym.Side(up,r,d)) ->
    Sym.Side(up,Nat.add(a,b),Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d))):
  +p = D.push(Nat.mul(2n,d),q,r)
  +v = D.push(Nat.mul(2n,d),q,d)
  +x = Nat.add(a,b)
  +y = Nat.add(Nat.mul(q,d),Nat.mul(1n+q,d))
  +l = Equal.trans(Nat,p,n,x,rank,Equal.sym(Nat,x,n,sum))
  +h = midpoint(q,d)
  %l : Sym.Side(up,_,y)
  %h : Sym.Side(up,p,_)
  compare(up,q,d,r,side)
