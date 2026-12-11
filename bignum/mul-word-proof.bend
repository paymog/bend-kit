import Base
import ./add-limbs-proof.bend as A
import ./add-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bound(+x: Nat,+m: Nat,+c: Nat,+r: Nat,hx: N.lt(x,r),hm: N.lt(m,r),hc: N.lt(c,r)) ->
  N.lt(Nat.add(Nat.mul(x,m),c),Nat.mul(r,r)):
  +xm = Nat.mul(x,m)
  +xr = Nat.mul(x,r)
  +mid = Nat.add(xr,c)
  +cap = Nat.mul(r,r)
  +edge = Nat.add(xr,r)
  N.lt_of_le_of_lt(Nat.add(xm,c),mid,cap,N.add_le_add_right(xm,xr,c,N.mul_le_mul_left(m,r,x,N.le_of_lt(m,r,hm))),
    N.lt_of_lt_of_le(mid,edge,cap,N.add_lt_add_left(c,r,xr,hc),
      A.le.rewrite(Nat.mul(1n+x,r),edge,cap,N.succ_mul(x,r),N.mul_le_mul_right(1n+x,r,r,N.succ_le_of_lt(x,r,hx)))))

def product.exact(+x: U32,+m: U32,+top: Nat,e: {top == L.pow2(32n) : Nat},h: N.lt(Nat.mul(U32.to_nat(x),U32.to_nat(m)),top)) ->
  {U32.to_nat(U32.mul(x,m)) == Nat.mul(U32.to_nat(x),U32.to_nat(m)) : Nat}:
  L.u32_mul_nat(x,m,(%e : N.lt(Nat.mul(U32.to_nat(x),U32.to_nat(m)),_); h))

def product.word(+x: U32,+m: U32,+c: U32,+top: Nat,+cap: {top == L.pow2(32n) : Nat},
  +h: N.lt(Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)),top)) ->
  {U32.to_nat(U32.add(U32.mul(x,m),c)) == Nat.add(Nat.mul(U32.to_nat(x),U32.to_nat(m)),U32.to_nat(c)) : Nat}:
  +p = U32.mul(x,m)
  +n = Nat.mul(U32.to_nat(x),U32.to_nat(m))
  +t = Nat.add(n,U32.to_nat(c))
  +ep = product.exact(x,m,top,cap,N.lt_of_le_of_lt(n,t,top,N.le_add_right(n,U32.to_nat(c)),h))
  +hs : N.lt(Nat.add(U32.to_nat(p),U32.to_nat(c)),top) =
    (%Equal.sym(Nat,U32.to_nat(p),n,ep) : N.lt(Nat.add(_,U32.to_nat(c)),top); h)
  Equal.trans(Nat,U32.to_nat(U32.add(p,c)),Nat.add(U32.to_nat(p),U32.to_nat(c)),t,A.plus.exact(p,c,top,cap,hs),
    Equal.cong(Nat,Nat,v => Nat.add(v,U32.to_nat(c)),U32.to_nat(p),n,ep))

def radix.fold(+r: Nat,+x: Nat,+t: Nat,+m: Nat,+c: Nat) ->
  {Nat.add(Nat.add(Nat.mul(x,m),c),Nat.mul(r,Nat.mul(t,m))) == Nat.add(Nat.mul(Nat.add(x,Nat.mul(r,t)),m),c) : Nat}:
  +p = Nat.mul(x,m)
  +q = Nat.mul(r,Nat.mul(t,m))
  %Equal.sym(Nat,Nat.mul(Nat.add(x,Nat.mul(r,t)),m),Nat.add(p,Nat.mul(Nat.mul(r,t),m)),N.add_mul(x,Nat.mul(r,t),m)) :
    {Nat.add(Nat.add(p,c),q) == Nat.add(_,c) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(r,t),m),q,N.mul_assoc(r,t,m)) : {Nat.add(Nat.add(p,c),q) == Nat.add(Nat.add(p,_),c) : Nat}
  A.swap_last(p,c,q)

def fold(+r: Nat,+x: Nat,+t: Nat,+m: Nat,+c: Nat,+q: Nat,+d: Nat,+w: Nat,
  split: {Nat.add(d,Nat.mul(r,q)) == w : Nat},total: {w == Nat.add(Nat.mul(x,m),c) : Nat}) ->
  {Nat.add(d,Nat.mul(r,Nat.add(Nat.mul(t,m),q))) == Nat.add(Nat.mul(Nat.add(x,Nat.mul(r,t)),m),c) : Nat}:
  +p = Nat.mul(t,m)
  +rp = Nat.mul(r,p)
  +head = Nat.add(Nat.mul(x,m),c)
  +target = Nat.add(Nat.mul(Nat.add(x,Nat.mul(r,t)),m),c)
  Equal.trans(Nat,Nat.add(d,Nat.mul(r,Nat.add(p,q))),Nat.add(w,rp),target,D.fold_step(r,q,d,w,p,split),
    Equal.trans(Nat,Nat.add(w,rp),Nat.add(head,rp),target,
      Equal.cong(Nat,Nat,v => Nat.add(v,rp),w,head,total),radix.fold(r,x,t,m,c)))
