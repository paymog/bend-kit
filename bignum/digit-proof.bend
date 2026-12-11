import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./add-limbs-proof.bend as A
import ./sub-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lone(+base: U32,z: Bool,+x: U32,h: N.lt(U32.to_nat(x),U32.to_nat(base))) ->
  M.digits(base,B.Mag.lone(z,x)):
  match z:
    case True{}: Unit{}
    case False{}: (h,Unit{})

def cons(+base: U32,+x: U32,+xs: M.Limbs,h: N.lt(U32.to_nat(x),U32.to_nat(base)),dx: M.digits(base,xs)) ->
  M.digits(base,B.Mag.cons(x,xs)):
  match xs:
    case Nil{}: lone(base,U32.is_zero(x),x,h)
    case y <> t: (h,dx)

def norm(+base: U32,+xs: M.Limbs,d: M.digits(base,xs)) -> M.digits(base,B.Mag.norm(xs)):
  match xs:
    case Nil{}: Unit{}
    case +h <> +t:
      (hd,td) = d
      cons(base,h,B.Mag.norm(t),hd,norm(base,t,td))

def rem.lit(+base: U32,+word: U32,e: {base == 10000 : U32},pos: N.lt(0n,U32.to_nat(base))) ->
  N.lt(U32.to_nat(U32.mod(word,10000)),U32.to_nat(base)):
  %e : N.lt(U32.to_nat(U32.mod(word,_)),U32.to_nat(base))
  W.remainder(word,base,U32.to_nat(base),pos,{==})

def carry.lit(+base: U32,+word: U32,+r: Nat,e: {base == 10000 : U32},
  er: {U32.to_nat(base) == r : Nat},pos: N.lt(0n,U32.to_nat(base)),
  h: N.lt(U32.to_nat(word),Nat.mul(2n,r))) -> N.lt(U32.to_nat(U32.div(word,10000)),2n):
  %e : N.lt(U32.to_nat(U32.div(word,_)),2n)
  A.carry_bound(word,base,r,er,pos,h)

def to.radix(+base: U32,+r: Nat,+x: U32,e: {U32.to_nat(base) == r : Nat},h: N.lt(U32.to_nat(x),U32.to_nat(base))) ->
  N.lt(U32.to_nat(x),r):
  %e : N.lt(U32.to_nat(x),_)
  h

def from.radix(+base: U32,+r: Nat,+x: U32,e: {U32.to_nat(base) == r : Nat},h: N.lt(U32.to_nat(x),r)) ->
  N.lt(U32.to_nat(x),U32.to_nat(base)):
  %Equal.sym(Nat,U32.to_nat(base),r,e) : N.lt(U32.to_nat(x),_)
  h

def digits.cons(+base: U32,+x: U32,+xs: M.Limbs,h: N.lt(U32.to_nat(x),U32.to_nat(base)),d: M.digits(base,xs)) ->
  M.digits(base,x <> xs):
  (h,d)

def inc.keep_word(+base: U32,xs: M.Limbs,w: U32,h: M.digits(base,xs)) -> M.digits(base,B.Mag.inc(xs,True{},w)):
  match xs:
    case Nil{}: h
    case x <> t: h

def inc(+base: U32,+r: Nat,+top: Nat,+e: {base == 10000 : U32},+er: {U32.to_nat(base) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(base)),+two: N.le(2n,r),+xs: M.Limbs,z: Bool,+c: U32,
  hc: N.lt(U32.to_nat(c),2n),h: M.digits(base,xs)) -> M.digits(base,B.Mag.inc(xs,z,c)):
  match xs z:
    case a True{}: inc.keep_word(base,a,c,h)
    case Nil{} False{}:
      digits.cons(base,c,Nil{},from.radix(base,r,c,er,N.lt_of_lt_of_le(U32.to_nat(c),2n,r,hc,two)),Unit{})
    case +x <> +t False{}:
      (xd,td) = h
      +s = U32.add(x,c)
      +q = U32.div(s,10000)
      +bh = A.step_bound(U32.to_nat(x),U32.to_nat(c),r,to.radix(base,r,x,er,xd),hc)
      +eq = A.plus.exact(x,c,top,cap,N.lt_of_lt_of_le(Nat.add(U32.to_nat(x),U32.to_nat(c)),Nat.mul(2n,r),top,bh,fit))
      +qh = carry.lit(base,s,r,e,er,pos,A.word_bound(x,c,r,eq,bh))
      +d = U32.mod(s,10000)
      +rest = B.Mag.inc(t,U32.is_zero(q),q)
      digits.cons(base,d,rest,rem.lit(base,s,e,pos),inc(base,r,top,e,er,cap,fit,pos,two,t,U32.is_zero(q),q,qh,td))

def add.empty(+base: U32,+xs: M.Limbs,+c: U32,h: M.digits(base,B.Mag.inc(xs,U32.is_zero(c),c))) ->
  M.digits(base,B.Mag.add(xs,Nil{},c)):
  match xs:
    case Nil{}: h
    case x <> t: h

def add.empty_left(+base: U32,+xs: M.Limbs,+c: U32,h: M.digits(base,B.Mag.inc(xs,U32.is_zero(c),c))) ->
  M.digits(base,B.Mag.add(Nil{},xs,c)):
  match xs:
    case Nil{}: h
    case x <> t: h

def add.in(+base: U32,+r: Nat,+top: Nat,+e: {base == 10000 : U32},+er: {U32.to_nat(base) == r : Nat},+cap: {top == L.pow2(32n) : Nat},
  +fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(base)),+two: N.le(2n,r),+xs: M.Limbs,+ys: M.Limbs,+c: U32,
  hc: N.lt(U32.to_nat(c),2n),dx: M.digits(base,xs),dy: M.digits(base,ys)) -> M.digits(base,B.Mag.add(xs,ys,c)):
  match xs ys:
    case Nil{} +b: add.empty_left(base,b,c,inc(base,r,top,e,er,cap,fit,pos,two,b,U32.is_zero(c),c,hc,dy))
    case +x <> +t Nil{}: add.empty(base,x <> t,c,inc(base,r,top,e,er,cap,fit,pos,two,x <> t,U32.is_zero(c),c,hc,dx))
    case +x <> +a +y <> +b:
      (xd,xt) = dx
      (yd,yt) = dy
      +xn = U32.to_nat(x)
      +yn = U32.to_nat(y)
      +cn = U32.to_nat(c)
      +xb = to.radix(base,r,x,er,xd)
      +yb = to.radix(base,r,y,er,yd)
      +pair = A.pair_bound(xn,yn,r,xb,yb)
      +three = A.triple_bound(xn,yn,cn,r,xb,yb,hc)
      +w = U32.add(U32.add(x,y),c)
      +q = U32.div(w,10000)
      +eq = A.add_word(x,y,c,r,top,cap,fit,pair,three)
      +qh = carry.lit(base,w,r,e,er,pos,A.word.lt(w,Nat.add(Nat.add(xn,yn),cn),Nat.mul(2n,r),eq,three))
      digits.cons(base,U32.mod(w,10000),B.Mag.add(a,b,q),rem.lit(base,w,e,pos),add.in(base,r,top,e,er,cap,fit,pos,two,a,b,q,qh,xt,yt))

def add(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),two: N.le(2n,r),+xs: M.Limbs,+ys: M.Limbs,+c: U32,
  hc: N.lt(U32.to_nat(c),2n),dx: M.digits(10000,xs),dy: M.digits(10000,ys)) -> M.digits(10000,B.Mag.add(xs,ys,c)):
  add.in(10000,r,top,{==},er,cap,fit,pos,two,xs,ys,c,hc,dx,dy)

def dec.keep(+base: U32,xs: M.Limbs,w: U32,h: M.digits(base,xs)) -> M.digits(base,B.Mag.dec(xs,True{},w)):
  match xs:
    case Nil{}: h
    case x <> t: h

def dec(+base: U32,+e: {base == 10000 : U32},+pos: N.lt(0n,U32.to_nat(base)),+xs: M.Limbs,z: Bool,+w: U32,h: M.digits(base,xs)) ->
  M.digits(base,B.Mag.dec(xs,z,w)):
  match xs z:
    case a True{}: dec.keep(base,a,w,h)
    case Nil{} False{}: Unit{}
    case +x <> +t False{}:
      (xd,td) = h
      +s = U32.sub(U32.add(x,10000),w)
      +q = U32.sub(1,U32.div(s,10000))
      (rem.lit(base,s,e,pos),dec(base,e,pos,t,U32.is_zero(q),q,td))

def sub.empty(+base: U32,+xs: M.Limbs,+w: U32,h: M.digits(base,B.Mag.dec(xs,U32.is_zero(w),w))) ->
  M.digits(base,B.Mag.sub(xs,Nil{},w)):
  match xs:
    case Nil{}: h
    case x <> t: h

def sub(+base: U32,+e: {base == 10000 : U32},+pos: N.lt(0n,U32.to_nat(base)),+xs: M.Limbs,+ys: M.Limbs,+w: U32,h: M.digits(base,xs)) ->
  M.digits(base,B.Mag.sub(xs,ys,w)):
  match xs ys:
    case +a Nil{}: sub.empty(base,a,w,dec(base,e,pos,a,U32.is_zero(w),w,h))
    case Nil{} y <> b: Unit{}
    case +x <> +a +y <> +b:
      (xd,td) = h
      +s = U32.sub(U32.sub(U32.add(x,10000),y),w)
      +q = U32.sub(1,U32.div(s,10000))
      (rem.lit(base,s,e,pos),sub(base,e,pos,a,b,q,td))
