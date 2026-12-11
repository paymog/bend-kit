import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-limb-proof.bend as P
import ./mul-word-proof.bend as WordProof
import ./mul-kara-proof.bend as K
import ./norm-top-proof.bend as T
import ./order-proof.bend as O
import ./div-top-proof.bend as Top
import ./div-prefix-proof.bend as Prefix
import ./add-limbs-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def lt.right(+x: Nat,+a: Nat,+b: Nat,e: {a == b : Nat},h: N.lt(x,a)) -> N.lt(x,b):
  %e : N.lt(x,_)
  h

def word.carry(+r: Nat,+cap: Nat,settings: K.Settings<r,cap>,+x: U32,+m: U32,+c: U32,
  dx: N.lt(U32.to_nat(x),U32.to_nat(10000)),hm: N.lt(U32.to_nat(m),r),hc: N.lt(U32.to_nat(c),r)) ->
  N.lt(U32.to_nat(U32.div(U32.add(U32.mul(x,m),c),10000)),r):
  K.Settings{+er,ec,_,fit,pos,_} = settings
  +x0 = U32.to_nat(x)
  +m0 = U32.to_nat(m)
  +c0 = U32.to_nat(c)
  +b = U32.to_nat(10000)
  +sum = Nat.add(Nat.mul(x0,m0),c0)
  +word = U32.add(U32.mul(x,m),c)
  +limit = Nat.mul(r,r)
  +lim = Nat.mul(r,b)
  +room = WordProof.bound(x0,m0,c0,r,O.digit(10000,r,x,er,dx),hm,hc)
  +eq = WordProof.product.word(x,m,c,cap,ec,N.lt_of_lt_of_le(sum,limit,cap,room,fit))
  +cast = Equal.cong(Nat,Nat,v => Nat.mul(r,v),b,r,er)
  A.div.small(word,10000,r,pos,lt.right(U32.to_nat(word),limit,lim,Equal.sym(Nat,lim,limit,cast),A.word.lt(word,sum,limit,eq,room)))

def eval(+r: Nat,+cap: Nat,settings: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,+c: U32,
  dm: N.lt(U32.to_nat(m),r),dc: N.lt(U32.to_nat(c),r),ds: M.digits(10000,xs)) ->
  P.Eval<r,B.Mag.mul1(xs,m,c),Nat.add(Nat.mul(M.value(r,xs),U32.to_nat(m)),U32.to_nat(c))>:
  K.Settings{er,ec,_,fit,pos,_} = settings
  P.mul1(r,cap,er,ec,fit,pos,xs,m,c,dm,dc,ds)

def cons.top(+r: Nat,+w: U32,+xs: M.Limbs,top: M.top.ok(xs),h: N.lt(0n,M.value(r,w <> xs))) -> M.top.ok(w <> xs):
  match xs:
    case Nil{}: lt.right(0n,M.value(r,w <> Nil{}),U32.to_nat(w),Top.single(r,w),h)
    case x <> t: top

def mul.top(+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,+c: U32,
  +dr: N.lt(0n,r),+hm: N.lt(U32.to_nat(m),r),+pm: N.lt(0n,U32.to_nat(m)),+hc: N.lt(U32.to_nat(c),r),
  +dx: M.digits(10000,xs),+tx: M.top.ok(xs)) -> M.top.ok(B.Mag.mul1(xs,m,c)):
  match xs:
    case Nil{}: T.lone(U32.is_zero(c),c,{==})
    case +a <> +as:
      (ad,td) = dx
      +w = U32.add(U32.mul(a,m),c)
      +q = U32.div(w,10000)
      +d = U32.mod(w,10000)
      +rest = B.Mag.mul1(as,m,q)
      +out : M.Limbs = d <> rest
      +p = Nat.mul(M.value(r,a <> as),U32.to_nat(m))
      +n = Nat.add(p,U32.to_nat(c))
      +hq = word.carry(r,cap,env,a,m,c,ad,hm,hc)
      +eq = K.value(r,out,n,eval(r,cap,env,a <> as,m,c,hm,hc,dx))
      +nonzero = N.lt_of_lt_of_le(0n,p,n,Prefix.product.pos(M.value(r,a <> as),U32.to_nat(m),M.positive(r,as,a,dr,tx),pm),N.le_add_right(p,U32.to_nat(c)))
      cons.top(r,d,rest,mul.top(r,cap,env,as,m,q,dr,hm,pm,hq,td,O.top.tail(a,as,tx)),
        lt.right(0n,n,M.value(r,out),Equal.sym(Nat,M.value(r,out),n,eq),nonzero))

def scale.out(z: Bool,+xs: M.Limbs,+m: U32) -> M.Limbs:
  B.Mag.if(M.Limbs,z,u => Nil{},u => B.Mag.mul1(xs,m,0))

def top.case(z: Bool,+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,
  e: {U32.is_zero(m) == z : Bool},+h: N.lt(0n,r),hm: N.lt(U32.to_nat(m),r),dx: M.digits(10000,xs),tx: M.top.ok(xs)) -> M.top.ok(scale.out(z,xs,m)):
  match z:
    case True{}: Unit{}
    case False{}: mul.top(r,cap,env,xs,m,0,h,hm,T.nonzero(m,e),h,dx,tx)

def top(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,
  h: N.lt(0n,r),hm: N.lt(U32.to_nat(m),r),dx: M.digits(10000,xs),tx: M.top.ok(xs)) -> M.top.ok(B.Mag.scale(xs,m)):
  top.case(U32.is_zero(m),r,cap,env,xs,m,{==},h,hm,dx,tx)

def value.case(z: Bool,+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,
  e: {U32.is_zero(m) == z : Bool},h: N.lt(0n,r),hm: N.lt(U32.to_nat(m),r),dx: M.digits(10000,xs)) ->
  P.Eval<r,scale.out(z,xs,m),Nat.mul(M.value(r,xs),U32.to_nat(m))>:
  match z:
    case True{}:
      +n = M.value(r,xs)
      +mn = U32.to_nat(m)
      P.Eval{Unit{},Equal.sym(Nat,Nat.mul(n,mn),0n,Equal.trans(Nat,Nat.mul(n,mn),Nat.mul(n,0n),0n,
        Equal.cong(Nat,Nat,w => Nat.mul(n,w),mn,0n,M.zero.eq(m,e)),N.mul_zero(n)))}
    case False{}:
      +n = Nat.mul(M.value(r,xs),U32.to_nat(m))
      %N.add_zero(n) : P.Eval<r,B.Mag.mul1(xs,m,0),_>
      eval(r,cap,env,xs,m,0,hm,h,dx)

def value(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,+xs: M.Limbs,+m: U32,
  h: N.lt(0n,r),hm: N.lt(U32.to_nat(m),r),dx: M.digits(10000,xs)) -> P.Eval<r,B.Mag.scale(xs,m),Nat.mul(M.value(r,xs),U32.to_nat(m))>:
  value.case(U32.is_zero(m),r,cap,env,xs,m,{==},h,hm,dx)
