import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./add-proof.bend as D
import ./sub-word-proof.bend as R

type Quotient<-b: Nat,-x: Nat,-q: Nat> is Data:
  Quotient{lo: N.le(Nat.mul(q,b),x), hi: N.lt(x,Nat.mul(1n+q,b))}

def next.lower(+b: Nat,+x: Nat,+q: Nat,+d: Nat,lo: N.le(Nat.mul(q,b),x),bad: N.lt(x,Nat.mul(1n+d,b))) -> N.le(q,d):
  N.le_of_lt_succ(q,d,N.lt_of_mul_lt_mul_right(q,1n+d,b,N.lt_of_le_of_lt(Nat.mul(q,b),x,Nat.mul(1n+d,b),lo,bad)))

def exact(+b: Nat,+x: Nat,+q: Nat,+d: Nat,hi: N.lt(x,Nat.mul(1n+q,b)),ok: N.le(Nat.mul(d,b),x),h: N.le(q,d)) ->
  {d == q : Nat}:
  N.le_antisymm(d,q,next.lower(b,x,d,q,ok,hi),h)

def reconstruction(+b: Nat,+x: Nat,+q: Nat,h: N.le(Nat.mul(q,b),x)) ->
  {Nat.add(Nat.sub(x,Nat.mul(q,b)),Nat.mul(q,b)) == x : Nat}:
  N.sub_add_cancel(x,Nat.mul(q,b),h)
def remainder(+b: Nat,+x: Nat,+q: Nat,h: Quotient<b,x,q>) -> N.lt(Nat.sub(x,Nat.mul(q,b)),b):
  Quotient{lo,hi} = h
  +p = Nat.mul(q,b)
  +v = Nat.sub(x,p)
  +sum = Nat.add(v,p)
  +bound : N.lt(sum,Nat.add(b,p)) = (%Equal.sym(Nat,sum,x,reconstruction(b,x,q,lo)) : N.lt(_,Nat.add(b,p)); hi)
  N.lt_of_add_lt_add_right(v,b,p,bound)

def product.pred(+b: Nat,+d: Nat) -> {Nat.sub(Nat.mul(1n+d,b),b) == Nat.mul(d,b) : Nat}:
  +p = Nat.mul(d,b)
  %Equal.sym(Nat,Nat.add(b,p),Nat.add(p,b),N.add_comm(b,p)) : {Nat.sub(_,b) == p : Nat}
  N.add_sub_cancel(p,b)

def from.div(+b: Nat,+x: Nat,+pos: N.lt(0n,b)) -> Quotient<b,x,Nat.div(x,b)>:
  +q = Nat.div(x,b)
  +v = Nat.mul(q,b)
  +r = Nat.mod(x,b)
  +s = Nat.add(v,r)
  +u = Nat.mul(1n+q,b)
  +e = D.divmod(x,b,pos)
  +lo = N.div_mul_le_self(x,b)
  +step = N.add_lt_add_left(r,b,v,R.rem.limit(x,b,pos))
  +hi : N.lt(x,u) = (%e : N.lt(_,u); %N.add_comm(v,b) : N.lt(s,_); step)
  Quotient{lo,hi}

def div.bound(+b: Nat,+x: Nat,+r: Nat,h: N.lt(x,Nat.mul(r,b))) -> N.lt(Nat.div(x,b),r):
  +q = Nat.div(x,b)
  N.lt_of_mul_lt_mul_right(q,r,b,N.lt_of_le_of_lt(Nat.mul(q,b),x,Nat.mul(r,b),N.div_mul_le_self(x,b),h))
