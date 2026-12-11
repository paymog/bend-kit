import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./order-proof.bend as Order
import ./sub-model-proof.bend as S
import ./sub-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def dec.keep(+r: Nat,+xs: M.Limbs,+w: U32,e: {U32.is_zero(w) == True{} : Bool}) ->
  {Nat.add(M.value(r,B.Mag.dec(xs,True{},w)),U32.to_nat(w)) == M.value(r,xs) : Nat}:
  match xs:
    case Nil{}: M.zero.eq(w,e)
    case +x <> +t:
      +v = M.value(r,x <> t)
      %Equal.sym(Nat,U32.to_nat(w),0n,M.zero.eq(w,e)) : {Nat.add(v,_) == v : Nat}
      N.add_zero(v)

def dec.join(+r: Nat,+x: U32,+w: U32,+xs: M.Limbs,+q: U32,+d: U32,
  ed: {U32.mod(U32.sub(U32.add(x,10000),w),10000) == d : U32},
  eq: {U32.sub(1,U32.div(U32.sub(U32.add(x,10000),w),10000)) == q : U32},
  lo: {Nat.add(U32.to_nat(d),Nat.add(0n,U32.to_nat(w))) == Nat.add(U32.to_nat(x),Nat.mul(r,U32.to_nat(q))) : Nat},
  hi: {Nat.add(M.value(r,B.Mag.dec(xs,U32.is_zero(q),q)),U32.to_nat(q)) == M.value(r,xs) : Nat}) ->
  {Nat.add(M.value(r,B.Mag.dec(x <> xs,False{},w)),U32.to_nat(w)) == M.value(r,x <> xs) : Nat}:
  +v = U32.sub(U32.add(x,10000),w)
  +k = U32.sub(1,U32.div(v,10000))
  +target = M.value(r,x <> xs)
  %Equal.sym(U32,U32.mod(v,10000),d,ed) : {Nat.add(M.value(r,_ <> B.Mag.dec(xs,U32.is_zero(k),k)),U32.to_nat(w)) == target : Nat}
  %Equal.sym(U32,k,q,eq) : {Nat.add(M.value(r,d <> B.Mag.dec(xs,U32.is_zero(_),_)),U32.to_nat(w)) == target : Nat}
  S.dec.fold(r,U32.to_nat(x),U32.to_nat(d),U32.to_nat(w),U32.to_nat(q),M.value(r,xs),M.value(r,B.Mag.dec(xs,U32.is_zero(q),q)),lo,hi)

def dec(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+xs: M.Limbs,stop: Bool,+w: U32,
  z: {U32.is_zero(w) == stop : Bool},dw: N.lt(U32.to_nat(w),2n),dx: M.digits(10000,xs),h: N.le(U32.to_nat(w),M.value(r,xs))) ->
  {Nat.add(M.value(r,B.Mag.dec(xs,stop,w)),U32.to_nat(w)) == M.value(r,xs) : Nat}:
  match xs stop:
    case s True{}: dec.keep(r,s,w,z)
    case Nil{} False{}:
      Equal.trans(Nat,Nat.add(0n,U32.to_nat(w)),U32.to_nat(w),0n,N.zero_add(U32.to_nat(w)),N.le_zero_eq(U32.to_nat(w),h))
    case +x <> +a False{}:
      (xd,xt) = dx
      +t = U32.sub(U32.add(x,10000),w)
      +d = U32.mod(t,10000)
      +q = U32.sub(1,U32.div(t,10000))
      +cert : W.Borrow<r,U32.to_nat(x),0n,U32.to_nat(w),U32.to_nat(d),U32.to_nat(q)> =
        W.dec_word(r,top,10000,x,w,er,cap,fit,pos,Order.digit(10000,r,x,er,xd),dw)
      +dn = U32.to_nat(d)
      +xn = U32.to_nat(x)
      +wn = U32.to_nat(w)
      +qn = U32.to_nat(q)
      +lo = W.restores(r,xn,0n,wn,dn,qn,cert)
      +dd = W.digit(r,xn,0n,wn,dn,qn,cert)
      +qb = W.next(r,xn,0n,wn,dn,qn,cert)
      +tail = S.dec.tail(r,U32.to_nat(x),U32.to_nat(w),U32.to_nat(d),U32.to_nat(q),M.value(r,a),dd,lo,h)
      dec.join(r,x,w,a,q,d,{==},{==},lo,dec(r,top,er,cap,fit,pos,a,U32.is_zero(q),q,{==},qb,xt,tail))

def sub.join(+r: Nat,+x: U32,+y: U32,+w: U32,+xs: M.Limbs,+ys: M.Limbs,+q: U32,+d: U32,
  ed: {U32.mod(U32.sub(U32.sub(U32.add(x,10000),y),w),10000) == d : U32},
  eq: {U32.sub(1,U32.div(U32.sub(U32.sub(U32.add(x,10000),y),w),10000)) == q : U32},
  lo: {Nat.add(U32.to_nat(d),Nat.add(U32.to_nat(y),U32.to_nat(w))) == Nat.add(U32.to_nat(x),Nat.mul(r,U32.to_nat(q))) : Nat},
  hi: {Nat.add(Nat.add(M.value(r,B.Mag.sub(xs,ys,q)),M.value(r,ys)),U32.to_nat(q)) == M.value(r,xs) : Nat}) ->
  {Nat.add(Nat.add(M.value(r,B.Mag.sub(x <> xs,y <> ys,w)),M.value(r,y <> ys)),U32.to_nat(w)) == M.value(r,x <> xs) : Nat}:
  +t = U32.sub(U32.sub(U32.add(x,10000),y),w)
  +k = U32.sub(1,U32.div(t,10000))
  +b = M.value(r,y <> ys)
  +a = M.value(r,x <> xs)
  %Equal.sym(U32,U32.mod(t,10000),d,ed) : {Nat.add(Nat.add(M.value(r,_ <> B.Mag.sub(xs,ys,k)),b),U32.to_nat(w)) == a : Nat}
  %Equal.sym(U32,k,q,eq) : {Nat.add(Nat.add(M.value(r,d <> B.Mag.sub(xs,ys,_)),b),U32.to_nat(w)) == a : Nat}
  S.fold(r,U32.to_nat(x),U32.to_nat(y),U32.to_nat(d),U32.to_nat(w),U32.to_nat(q),M.value(r,xs),M.value(r,ys),
    M.value(r,B.Mag.sub(xs,ys,q)),lo,hi)

def empty.sub(+xs: M.Limbs,+w: U32) -> {B.Mag.sub(xs,Nil{},w) == B.Mag.dec(xs,U32.is_zero(w),w) : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case x <> t: {==}

def empty.join(+r: Nat,+xs: M.Limbs,+w: U32,
  h: {Nat.add(M.value(r,B.Mag.dec(xs,U32.is_zero(w),w)),U32.to_nat(w)) == M.value(r,xs) : Nat}) ->
  {Nat.add(Nat.add(M.value(r,B.Mag.sub(xs,Nil{},w)),0n),U32.to_nat(w)) == M.value(r,xs) : Nat}:
  +dec = B.Mag.dec(xs,U32.is_zero(w),w)
  %Equal.sym(M.Limbs,B.Mag.sub(xs,Nil{},w),dec,empty.sub(xs,w)) : {Nat.add(Nat.add(M.value(r,_),0n),U32.to_nat(w)) == M.value(r,xs) : Nat}
  %Equal.sym(Nat,Nat.add(M.value(r,dec),0n),M.value(r,dec),N.add_zero(M.value(r,dec))) : {Nat.add(_,U32.to_nat(w)) == M.value(r,xs) : Nat}
  h

def borrow.alone(+v: Nat,+w: Nat,h: N.le(Nat.add(0n,w),v)) -> N.le(w,v):
  %N.zero_add(w) : N.le(_,v)
  h

def sub(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+xs: M.Limbs,+ys: M.Limbs,+w: U32,
  dw: N.lt(U32.to_nat(w),2n),dx: M.digits(10000,xs),dy: M.digits(10000,ys),ty: M.top.ok(ys),
  h: N.le(Nat.add(M.value(r,ys),U32.to_nat(w)),M.value(r,xs))) ->
  {Nat.add(Nat.add(M.value(r,B.Mag.sub(xs,ys,w)),M.value(r,ys)),U32.to_nat(w)) == M.value(r,xs) : Nat}:
  match xs ys:
    case +a Nil{}:
      empty.join(r,a,w,dec(r,top,er,cap,fit,pos,a,U32.is_zero(w),w,{==},dw,dx,borrow.alone(M.value(r,a),U32.to_nat(w),h)))
    case Nil{} +y <> +b:
      +v = M.value(r,y <> b)
      +vp = M.positive(r,b,y,(%er : N.lt(0n,_); pos),ty)
      +lt = N.lt_of_lt_of_le(0n,v,Nat.add(v,U32.to_nat(w)),vp,N.le_add_right(v,U32.to_nat(w)))
      Empty.absurd({Nat.add(Nat.add(0n,v),U32.to_nat(w)) == 0n : Nat},N.lt_irrefl(0n)(N.lt_of_lt_of_le(0n,Nat.add(v,U32.to_nat(w)),0n,lt,h)))
    case +x <> +a +y <> +b:
      (xd,xt) = dx
      (yd,yt) = dy
      +t = U32.sub(U32.sub(U32.add(x,10000),y),w)
      +d = U32.mod(t,10000)
      +q = U32.sub(1,U32.div(t,10000))
      +cert : W.Borrow<r,U32.to_nat(x),U32.to_nat(y),U32.to_nat(w),U32.to_nat(d),U32.to_nat(q)> =
        W.step(r,top,10000,x,y,w,er,cap,fit,pos,Order.digit(10000,r,x,er,xd),Order.digit(10000,r,y,er,yd),dw)
      +dn = U32.to_nat(d)
      +xn = U32.to_nat(x)
      +yn = U32.to_nat(y)
      +wn = U32.to_nat(w)
      +qn = U32.to_nat(q)
      +lo = W.restores(r,xn,yn,wn,dn,qn,cert)
      +dd = W.digit(r,xn,yn,wn,dn,qn,cert)
      +qb = W.next(r,xn,yn,wn,dn,qn,cert)
      +tail = S.tail(r,U32.to_nat(x),U32.to_nat(y),U32.to_nat(w),U32.to_nat(d),U32.to_nat(q),M.value(r,a),M.value(r,b),dd,lo,h)
      sub.join(r,x,y,w,a,b,q,d,{==},{==},lo,sub(r,top,er,cap,fit,pos,a,b,q,qb,xt,yt,Order.top.tail(y,b,ty),tail))

def subtract(+a: Nat,+b: Nat,+o: Nat,e: {Nat.add(o,b) == a : Nat}) -> {o == Nat.sub(a,b) : Nat}:
  +sum = Nat.add(o,b)
  Equal.trans(Nat,o,Nat.sub(sum,b),Nat.sub(a,b),
    Equal.sym(Nat,Nat.sub(sum,b),o,N.add_sub_cancel(o,b)),
    Equal.cong(Nat,Nat,n => Nat.sub(n,b),sum,a,e))

def zero.bound(+a: Nat,+b: Nat,h: N.le(b,a)) -> N.le(Nat.add(b,0n),a):
  %Equal.sym(Nat,Nat.add(b,0n),b,N.add_zero(b)) : N.le(_,a)
  h

def norm.diff(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys),ty: M.top.ok(ys),h: N.le(M.value(r,ys),M.value(r,xs))) ->
  {M.value(r,B.Mag.norm(B.Mag.sub(xs,ys,0))) == Nat.sub(M.value(r,xs),M.value(r,ys)) : Nat}:
  +a = M.value(r,xs)
  +b = M.value(r,ys)
  +raw = B.Mag.sub(xs,ys,0)
  +o = M.value(r,raw)
  +s = Nat.add(o,b)
  +sum = sub(r,top,er,cap,fit,pos,xs,ys,0,{==},dx,dy,ty,zero.bound(a,b,h))
  Equal.trans(Nat,M.value(r,B.Mag.norm(raw)),o,Nat.sub(a,b),M.norm(r,raw),
    subtract(a,b,o,Equal.trans(Nat,s,Nat.add(s,0n),a,Equal.sym(Nat,Nat.add(s,0n),s,N.add_zero(s)),sum)))
