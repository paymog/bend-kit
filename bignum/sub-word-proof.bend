import Base
import ./add-limbs-proof.bend as Add
import ./add-proof.bend as A
import ./sub-model-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def less.sum(+y: Nat,+w: Nat,+r: Nat,dy: N.lt(y,r),dw: N.lt(w,2n)) -> N.le(Nat.add(y,w),r):
  +p = Nat.add(y,1n)
  N.le_trans(Nat.add(y,w),p,r,N.add_le_add_left(w,1n,y,N.le_of_lt_succ(w,1n,dw)),
    (%Equal.sym(Nat,p,1n+y,Add.add_one(y)) : N.le(_,r); N.succ_le_of_lt(y,r,dy)))

def sub.restore(+a: U32,+b: U32,+h: N.le(U32.to_nat(b),U32.to_nat(a))) ->
  {Nat.add(U32.to_nat(U32.sub(a,b)),U32.to_nat(b)) == U32.to_nat(a) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  %Equal.sym(Nat,U32.to_nat(U32.sub(a,b)),Nat.sub(x,y),L.u32_sub_nat(a,b,h)) : {Nat.add(_,y) == x : Nat}
  N.sub_add_cancel(x,y,h)

def le.right_sub(+w: Nat,+y: Nat,+a: Nat,h: N.le(Nat.add(y,w),a)) -> N.le(w,Nat.sub(a,y)):
  %N.add_sub_cancel(w,y) : N.le(_,Nat.sub(a,y))
  N.sub_le_sub_right(Nat.add(w,y),a,Add.le.rewrite(Nat.add(y,w),Nat.add(w,y),a,N.add_comm(y,w),h),y)

def sum.exact(+x: U32,+base: U32,+r: Nat,+top: Nat,+er: {U32.to_nat(base) == r : Nat},
  cap: {top == L.pow2(32n) : Nat},fit: N.le(Nat.mul(2n,r),top),lt: N.lt(U32.to_nat(x),r)) ->
  {U32.to_nat(U32.add(x,base)) == Nat.add(U32.to_nat(x),r) : Nat}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(base)
  +sum = Nat.add(a,r)
  +small : N.lt(sum,Nat.mul(2n,r)) =
    (%Equal.sym(Nat,Nat.mul(2n,r),Nat.add(r,r),Add.twice(r)) : N.lt(sum,_); N.add_lt_add_right(a,r,r,lt))
  +room : N.lt(Nat.add(a,b),top) =
    (%Equal.sym(Nat,b,r,er) : N.lt(Nat.add(a,_),top); N.lt_of_lt_of_le(sum,Nat.mul(2n,r),top,small,fit))
  Equal.trans(Nat,U32.to_nat(U32.add(x,base)),Nat.add(a,b),sum,Add.plus.exact(x,base,top,cap,room),
    Equal.cong(Nat,Nat,v => Nat.add(a,v),b,r,er))

def unshift(+u: U32,+y: U32,+w: U32,+n: Nat,+e: {U32.to_nat(u) == n : Nat},h: N.le(Nat.add(U32.to_nat(y),U32.to_nat(w)),n)) ->
  {Nat.add(U32.to_nat(U32.sub(U32.sub(u,y),w)),Nat.add(U32.to_nat(y),U32.to_nat(w))) == n : Nat}:
  +a = U32.to_nat(u)
  +b = U32.to_nat(y)
  +c = U32.to_nat(w)
  +s = U32.sub(u,y)
  +t = U32.to_nat(U32.sub(s,w))
  +h0 = S.le.right(Nat.add(b,c),n,a,Equal.sym(Nat,a,n,e),h)
  +yb = N.le_trans(b,Nat.add(b,c),a,N.le_add_right(b,c),h0)
  +ew = L.u32_sub_nat(u,y,yb)
  +wc = S.le.right(c,Nat.sub(a,b),U32.to_nat(s),Equal.sym(Nat,U32.to_nat(s),Nat.sub(a,b),ew),le.right_sub(c,b,a,h0))
  +restored = Equal.trans(Nat,Nat.add(Nat.add(t,c),b),Nat.add(U32.to_nat(s),b),a,
    Equal.cong(Nat,Nat,n0 => Nat.add(n0,b),Nat.add(t,c),U32.to_nat(s),sub.restore(s,w,wc)),sub.restore(u,y,yb))
  Equal.trans(Nat,Nat.add(t,Nat.add(b,c)),Nat.add(Nat.add(t,c),b),n,
    Equal.trans(Nat,Nat.add(t,Nat.add(b,c)),Nat.add(t,Nat.add(c,b)),Nat.add(Nat.add(t,c),b),
      Equal.cong(Nat,Nat,v => Nat.add(t,v),Nat.add(b,c),Nat.add(c,b),N.add_comm(b,c)),
      Equal.sym(Nat,Nat.add(Nat.add(t,c),b),Nat.add(t,Nat.add(c,b)),N.add_assoc(t,c,b))),
    Equal.trans(Nat,Nat.add(Nat.add(t,c),b),a,n,restored,e))

def rem.limit(+v: Nat,b: Nat,pos: N.lt(0n,b)) -> N.lt(Nat.mod(v,b),b):
  match b:
    case 0n: Empty.absurd(N.lt(Nat.mod(v,0n),0n),N.lt_zero(0n)(pos))
    case 1n+p: N.mod_lt(v,p)

def remainder(+word: U32,+base: U32,+r: Nat,+pos: N.lt(0n,U32.to_nat(base)),er: {U32.to_nat(base) == r : Nat}) ->
  N.lt(U32.to_nat(U32.mod(word,base)),r):
  +b = U32.to_nat(base)
  +n = U32.to_nat(word)
  %er : N.lt(U32.to_nat(U32.mod(word,base)),_)
  Add.word.lt(U32.mod(word,base),Nat.mod(n,b),b,L.u32_mod_nat(word,base,pos),rem.limit(n,b,pos))

type Borrow<-r: Nat,-x: Nat,-y: Nat,-w: Nat,-d: Nat,-k: Nat> is Data:
  Borrow{digit: N.lt(d,r), next: N.lt(k,2n), eq: {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat}}

def digit(+r: Nat,x: Nat,y: Nat,w: Nat,+d: Nat,k: Nat,p: Borrow<r,x,y,w,d,k>) -> N.lt(d,r):
  Borrow{n,c,e} = p
  n

def next(r: Nat,x: Nat,y: Nat,w: Nat,d: Nat,+k: Nat,p: Borrow<r,x,y,w,d,k>) -> N.lt(k,2n):
  Borrow{n,c,e} = p
  c

def restores(+r: Nat,+x: Nat,+y: Nat,+w: Nat,+d: Nat,+k: Nat,p: Borrow<r,x,y,w,d,k>) ->
  {Nat.add(d,Nat.add(y,w)) == Nat.add(x,Nat.mul(r,k)) : Nat}:
  Borrow{n,c,e} = p
  e

def from_word(+r: Nat,+x: Nat,+y: Nat,+w: Nat,+word: U32,+base: U32,+er: {U32.to_nat(base) == r : Nat},
  +pos: N.lt(0n,U32.to_nat(base)),dx: N.lt(x,r),+e: {Nat.add(U32.to_nat(word),Nat.add(y,w)) == Nat.add(x,r) : Nat}) ->
  Borrow<r,x,y,w,U32.to_nat(U32.mod(word,base)),U32.to_nat(U32.sub(1,U32.div(word,base)))>:
  +t = U32.to_nat(word)
  +d = U32.mod(word,base)
  +q = U32.div(word,base)
  +k = U32.sub(1,q)
  +z = U32.to_nat(k)
  +n = Nat.add(x,r)
  +below : N.lt(n,Nat.mul(2n,r)) =
    (%Equal.sym(Nat,Nat.mul(2n,r),Nat.add(r,r),Add.twice(r)) : N.lt(n,_); N.add_lt_add_right(x,r,r,dx))
  +tb = N.lt_of_le_of_lt(t,n,Nat.mul(2n,r),S.le.right(t,Nat.add(t,Nat.add(y,w)),n,e,N.le_add_right(t,Nat.add(y,w))),below)
  +qb = N.le_of_lt_succ(U32.to_nat(q),1n,Add.carry_bound(word,base,r,er,pos,tb))
  +bor = sub.restore(1,q,qb)
  +zb = S.le.right(z,Nat.add(z,U32.to_nat(q)),1n,bor,N.le_add_right(z,U32.to_nat(q)))
  Borrow{remainder(word,base,r,pos,er),N.lt_succ_of_le(z,1n,zb),S.low(r,x,y,w,U32.to_nat(d),U32.to_nat(q),z,t,A.peel(word,base,r,er,pos),e,bor)}

def step(+r: Nat,+top: Nat,+base: U32,+x: U32,+y: U32,+w: U32,+er: {U32.to_nat(base) == r : Nat},
  cap: {top == L.pow2(32n) : Nat},fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(base)),
  +dx: N.lt(U32.to_nat(x),r),dy: N.lt(U32.to_nat(y),r),dw: N.lt(U32.to_nat(w),2n)) ->
  Borrow<r,U32.to_nat(x),U32.to_nat(y),U32.to_nat(w),
    U32.to_nat(U32.mod(U32.sub(U32.sub(U32.add(x,base),y),w),base)),
    U32.to_nat(U32.sub(1,U32.div(U32.sub(U32.sub(U32.add(x,base),y),w),base)))>:
  +xn = U32.to_nat(x)
  +yn = U32.to_nat(y)
  +wn = U32.to_nat(w)
  +u = U32.add(x,base)
  +t = U32.sub(U32.sub(u,y),w)
  +eq = sum.exact(x,base,r,top,er,cap,fit,dx)
  +cut = N.le_trans(Nat.add(yn,wn),r,Nat.add(xn,r),less.sum(yn,wn,r,dy,dw),N.le_add_left(r,xn))
  from_word(r,xn,yn,wn,t,base,er,pos,dx,unshift(u,y,w,Nat.add(xn,r),eq,cut))

def dec_word(+r: Nat,+top: Nat,+base: U32,+x: U32,+w: U32,+er: {U32.to_nat(base) == r : Nat},
  cap: {top == L.pow2(32n) : Nat},fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(base)),
  +dx: N.lt(U32.to_nat(x),r),dw: N.lt(U32.to_nat(w),2n)) ->
  Borrow<r,U32.to_nat(x),0n,U32.to_nat(w),U32.to_nat(U32.mod(U32.sub(U32.add(x,base),w),base)),
    U32.to_nat(U32.sub(1,U32.div(U32.sub(U32.add(x,base),w),base)))>:
  +xn = U32.to_nat(x)
  +wn = U32.to_nat(w)
  +u = U32.add(x,base)
  +t = U32.sub(u,w)
  +n = Nat.add(xn,r)
  +eq = sum.exact(x,base,r,top,er,cap,fit,dx)
  +le = N.le_trans(wn,1n,n,N.le_of_lt_succ(wn,1n,dw),
    N.le_trans(1n,r,n,N.succ_le_of_lt(0n,r,(%er : N.lt(0n,_); pos)),N.le_add_left(r,xn)))
  +restore = Equal.trans(Nat,Nat.add(U32.to_nat(t),wn),U32.to_nat(u),n,
    sub.restore(u,w,S.le.right(wn,n,U32.to_nat(u),Equal.sym(Nat,U32.to_nat(u),n,eq),le)),eq)
  from_word(r,xn,0n,wn,t,base,er,pos,dx,
    (%Equal.sym(Nat,Nat.add(0n,wn),wn,N.zero_add(wn)) : {Nat.add(U32.to_nat(t),_) == n : Nat}; restore))
