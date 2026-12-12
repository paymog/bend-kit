import Base
import ./decimal-fast-floor-join-proof.bend as Join
import ./decimal-fast-entry-room-proof.bend as Room
import ./decimal-fast-floor-scale-proof.bend as Scale
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-shift-bound-proof.bend as Bounds
import ./decimal-estimate-balance-proof.bend as Balance
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-fast-rational-ledger-proof.bend as Ledger
import ./decimal-fast-shift-word-proof.bend as Shift
import ./round-clz-proof.bend as Clz
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def endpoint_fit(+v: Nat,+m: Nat,+w: Nat,center: {m == Nat.mul(v,4n) : Nat},bound: N.lt(v,w)) -> N.le(2n+m,Nat.mul(w,4n)):
  +a = Nat.mul(v,4n)
  +b = Nat.mul(w,4n)
  +p = Nat.add(a,2n)
  +q = Nat.add(a,4n)
  +first = Equal.trans(Nat,2n+m,Nat.add(m,2n),p,N.add_comm(2n,m),Equal.cong(Nat,Nat,j => Nat.add(j,2n),m,a,center))
  +up = N.mul_le_mul_right(1n+v,w,4n,N.succ_le_of_lt(v,w,bound))
  +inc = Equal.trans(Nat,Nat.mul(1n+v,4n),Nat.add(4n,a),q,{==},N.add_comm(4n,a))
  Cell.le_left_at(2n+m,p,b,first,N.le_trans(p,q,b,N.add_le_add_left(2n,4n,a,{==}),
    Cell.le_left_at(q,Nat.mul(1n+v,4n),b,Equal.sym(Nat,Nat.mul(1n+v,4n),q,inc),up)))

def right_exponent(+s: Nat,+e: Nat) -> {Nat.add(63n,Nat.add(Nat.add(s,64n),e)) == Nat.add(Nat.add(e,s),127n) : Nat}:
  +v = Nat.add(s,64n)
  +a = Nat.add(63n,Nat.add(v,e))
  +b = Nat.add(Nat.add(v,e),63n)
  +c = Nat.add(Nat.add(v,63n),e)
  +d = Nat.add(Nat.add(s,127n),e)
  +out = Nat.add(Nat.add(e,s),127n)
  Equal.trans(Nat,a,b,out,N.add_comm(63n,Nat.add(v,e)),Equal.trans(Nat,b,c,out,Balance.sum_swap(v,e,63n),
    Equal.trans(Nat,c,d,out,Equal.cong(Nat,Nat,j => Nat.add(j,e),Nat.add(v,63n),Nat.add(s,127n),N.add_assoc(s,64n,63n)),
      Equal.trans(Nat,d,Nat.add(Nat.add(s,e),127n),out,Balance.sum_swap(s,127n,e),
        Equal.cong(Nat,Nat,j => Nat.add(j,127n),Nat.add(s,e),Nat.add(e,s),N.add_comm(s,e))))))

def exponent_room(+b: Nat,+s: Nat,+e: Nat,fit: N.le(Nat.add(b,3n),s)) -> N.le(Nat.add(Nat.add(b,2n),Nat.add(e,128n)),Nat.add(63n,Nat.add(Nat.add(s,64n),e))):
  +a = Nat.add(Nat.add(b,2n),Nat.add(e,128n))
  +v = Nat.add(Nat.add(e,b),130n)
  +x = Nat.add(Nat.add(e,Nat.add(b,3n)),127n)
  +u = Nat.add(Nat.add(e,s),127n)
  +z = Nat.add(63n,Nat.add(Nat.add(s,64n),e))
  +r = Equal.trans(Nat,a,v,x,Bounds.regroup(b,e,2n,128n),Equal.sym(Nat,x,v,
    Equal.trans(Nat,x,Nat.add(Nat.add(Nat.add(e,b),3n),127n),v,
      Equal.cong(Nat,Nat,j => Nat.add(j,127n),Nat.add(e,Nat.add(b,3n)),Nat.add(Nat.add(e,b),3n),Equal.sym(Nat,Nat.add(Nat.add(e,b),3n),Nat.add(e,Nat.add(b,3n)),N.add_assoc(e,b,3n))),
      N.add_assoc(Nat.add(e,b),3n,127n))))
  Cell.le_left_at(a,x,z,r,Cell.le_right_at(x,u,z,Equal.sym(Nat,z,u,right_exponent(s,e)),
    N.add_le_add_right(Nat.add(e,Nat.add(b,3n)),Nat.add(e,s),127n,N.add_le_add_left(Nat.add(b,3n),s,e,fit))))

def floor_fit(+b: Nat,+s: Nat,+e: Nat,+D0: Nat,+d: Nat,+m: Nat,+C: Nat,+lim: Nat,
    rank: {d == Nat.mul(L.pow2(Nat.add(Nat.add(s,64n),e)),D0) : Nat},lim_eq: {L.pow2(63n) == lim : Nat},
    shift: N.le(Nat.add(b,3n),s),operand: N.le(m,L.pow2(Nat.add(b,2n))),cache: N.lt(C,Nat.mul(L.pow2(Nat.add(e,128n)),D0))) ->
    N.lt(Nat.mul(m,C),Nat.mul(lim,d)):
  +j = Nat.add(Nat.add(s,64n),e)
  +p = Nat.add(b,2n)
  +q = Nat.add(e,128n)
  +w = Nat.mul(L.pow2(63n),Nat.mul(L.pow2(j),D0))
  +x = Nat.mul(m,C)
  +y = Nat.mul(lim,d)
  +move = Equal.trans(Nat,w,Nat.mul(lim,Nat.mul(L.pow2(j),D0)),y,
    Equal.cong(Nat,Nat,u => Nat.mul(u,Nat.mul(L.pow2(j),D0)),L.pow2(63n),lim,lim_eq),
    Equal.cong(Nat,Nat,u => Nat.mul(lim,u),Nat.mul(L.pow2(j),D0),d,Equal.sym(Nat,d,Nat.mul(L.pow2(j),D0),rank)))
  Floor.lt_right_at(x,w,y,move,Room.upper(m,C,D0,p,q,j,63n,Nat.add(p,q),Nat.add(63n,j),{==},{==},exponent_room(b,s,e,shift),operand,cache))

def span(+s: Nat,+e: Nat,+D0: Nat,+d: Nat,+C: Nat,rank: {d == Nat.mul(L.pow2(Nat.add(Nat.add(s,64n),e)),D0) : Nat},
    shift: N.le(s,63n),cache: N.le(Nat.mul(L.pow2(Nat.add(e,127n)),D0),C)) -> N.le(d,C):
  +q = Nat.add(Nat.add(s,64n),e)
  +r = Nat.add(e,127n)
  +fit = N.add_le_add_right(Nat.add(s,64n),127n,e,N.add_le_add_right(s,63n,64n,shift))
  Scale.unit(D0,C,d,q,r,rank,Cell.le_right_at(q,Nat.add(127n,e),r,N.add_comm(127n,e),fit),cache)
