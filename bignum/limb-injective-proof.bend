import Base
import ./magnitude-proof.bend as M
import ./div-fold-proof.bend as Fold
import ./div-short-proof.bend as Short
import ./order-proof.bend as O
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero.conflict(+n: Nat,e: {n == 0n : Nat},h: N.lt(0n,n)) -> Empty:
  N.lt_zero(0n)((%e : N.lt(0n,_); h))

def zero(+r: Nat,+xs: M.Limbs,p: N.lt(0n,r),h: M.top.ok(xs),e: {M.value(r,xs) == 0n : Nat}) -> {xs == Nil{} : M.Limbs}:
  match xs:
    case Nil{}: {==}
    case +x <> +t: Empty.absurd({x <> t == Nil{} : M.Limbs},zero.conflict(M.value(r,x <> t),e,M.positive(r,t,x,p,h)))

def pack(+r: Nat,+x: U32,+xs: M.Limbs) -> {Fold.pack(r,M.value(r,xs),U32.to_nat(x)) == M.value(r,x <> xs) : Nat}:
  +n = M.value(r,xs)
  Equal.cong(Nat,Nat,v => Nat.add(U32.to_nat(x),v),Nat.mul(n,r),Nat.mul(r,n),N.mul_comm(n,r))

def tail.value(+r: Nat,+x: U32,+xs: M.Limbs,h: N.lt(U32.to_nat(x),r)) -> {Nat.div(M.value(r,x <> xs),r) == M.value(r,xs) : Nat}:
  +q = M.value(r,xs)
  +a = Fold.pack(r,q,U32.to_nat(x))
  +b = M.value(r,x <> xs)
  Equal.trans(Nat,Nat.div(b,r),Nat.div(a,r),q,Equal.cong(Nat,Nat,v => Nat.div(v,r),b,a,Equal.sym(Nat,a,b,pack(r,x,xs))),Short.quotient(r,q,U32.to_nat(x),h))

def tail.same(+r: Nat,+x: U32,+y: U32,+xs: M.Limbs,+ys: M.Limbs,xr: N.lt(U32.to_nat(x),r),yr: N.lt(U32.to_nat(y),r),
  e: {M.value(r,x <> xs) == M.value(r,y <> ys) : Nat}) -> {M.value(r,xs) == M.value(r,ys) : Nat}:
  +a = M.value(r,x <> xs)
  +b = M.value(r,y <> ys)
  +sx = M.value(r,xs)
  +sy = M.value(r,ys)
  Equal.trans(Nat,sx,Nat.div(a,r),sy,Equal.sym(Nat,Nat.div(a,r),sx,tail.value(r,x,xs,xr)),
    Equal.trans(Nat,Nat.div(a,r),Nat.div(b,r),sy,Equal.cong(Nat,Nat,v => Nat.div(v,r),a,b,e),tail.value(r,y,ys,yr)))

def head.same(+r: Nat,+x: U32,+y: U32,+xs: M.Limbs,+ys: M.Limbs,t: {M.value(r,xs) == M.value(r,ys) : Nat},
  e: {M.value(r,x <> xs) == M.value(r,y <> ys) : Nat}) -> {x == y : U32}:
  +n = M.value(r,xs)
  +m = M.value(r,ys)
  +b = Nat.mul(r,m)
  +a = U32.to_nat(x)
  +c = U32.to_nat(y)
  +ee = Equal.trans(Nat,Nat.add(a,b),M.value(r,x <> xs),M.value(r,y <> ys),
    Equal.cong(Nat,Nat,v => Nat.add(a,Nat.mul(r,v)),m,n,Equal.sym(Nat,n,m,t)),e)
  L.u32_to_nat_inj(x,y,N.add_right_cancel(a,b,c,ee))

def pair.same(+x: U32,+y: U32,+xs: M.Limbs,+ys: M.Limbs,e: {x == y : U32},f: {xs == ys : M.Limbs}) -> {x <> xs == y <> ys : M.Limbs}:
  Equal.trans(M.Limbs,x <> xs,y <> xs,y <> ys,
    Equal.cong(U32,M.Limbs,v => v <> xs,x,y,e),
    Equal.cong(M.Limbs,M.Limbs,v => y <> v,xs,ys,f))

def inject(+base: U32,+r: Nat,+xs: M.Limbs,+ys: M.Limbs,+rad: {U32.to_nat(base) == r : Nat},+p: N.lt(0n,r),
  dx: M.digits(base,xs),dy: M.digits(base,ys),tx: M.top.ok(xs),ty: M.top.ok(ys),+e: {M.value(r,xs) == M.value(r,ys) : Nat}) -> {xs == ys : M.Limbs}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case +x <> +a Nil{}: zero(r,x <> a,p,tx,e)
    case Nil{} +y <> +b: Equal.sym(M.Limbs,y <> b,Nil{},zero(r,y <> b,p,ty,Equal.sym(Nat,0n,M.value(r,y <> b),e)))
    case +x <> +a +y <> +b:
      (hx,ax) = dx
      (hy,by) = dy
      +t = tail.same(r,x,y,a,b,O.digit(base,r,x,rad,hx),O.digit(base,r,y,rad,hy),e)
      pair.same(x,y,a,b,head.same(r,x,y,a,b,t,e),inject(base,r,a,b,rad,p,ax,by,O.top.tail(x,a,tx),O.top.tail(y,b,ty),t))
