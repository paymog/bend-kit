import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./signed-model-proof.bend as I
import ./order-proof.bend as O
import ./add-default-proof.bend as A
import ./sub-limbs-proof.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mixed(s: Bool,+a: Nat,+b: Nat) -> I.Int:
  match s:
    case False{}: I.diff(a,b)
    case True{}: I.diff(b,a)

def mixed.lt(s: Bool,+a: Nat,+b: Nat,h: N.le(a,b)) ->
  {mixed(s,a,b) == I.signed(Bool.not(s),Nat.sub(b,a)) : I.Int}:
  match s:
    case False{}: I.diff.le(a,b,h)
    case True{}: I.diff.ge(b,a,h)

def mixed.gt(s: Bool,+a: Nat,+b: Nat,h: N.le(b,a)) ->
  {mixed(s,a,b) == I.signed(s,Nat.sub(a,b)) : I.Int}:
  match s:
    case False{}: I.diff.ge(a,b,h)
    case True{}: I.diff.le(b,a,h)

def mixed.self(s: Bool,+a: Nat) -> {I.Pos{0n} == mixed(s,a,a) : I.Int}:
  match s:
    case False{}: Equal.sym(I.Int,I.diff(a,a),I.Pos{0n},I.diff.self(a))
    case True{}: Equal.sym(I.Int,I.diff(a,a),I.Pos{0n},I.diff.self(a))

def mixed.eq(+s: Bool,+a: Nat,+b: Nat,e: {a == b : Nat}) -> {I.Pos{0n} == mixed(s,a,b) : I.Int}:
  %e : {I.Pos{0n} == mixed(s,a,_) : I.Int}
  mixed.self(s,a)

def mk.sub(+r: Nat,+s: Bool,+xs: M.Limbs,+ys: M.Limbs,
  e: {M.value(r,B.Mag.norm(B.Mag.sub(xs,ys,0))) == Nat.sub(M.value(r,xs),M.value(r,ys)) : Nat}) ->
  {I.to_int(r,B.BigInt.mk(s,B.Mag.norm(B.Mag.sub(xs,ys,0)))) == I.signed(s,Nat.sub(M.value(r,xs),M.value(r,ys))) : I.Int}:
  +v = B.Mag.norm(B.Mag.sub(xs,ys,0))
  +d = Nat.sub(M.value(r,xs),M.value(r,ys))
  Equal.trans(I.Int,I.to_int(r,B.BigInt.mk(s,v)),I.signed(s,M.value(r,v)),I.signed(s,d),I.mk(r,s,v),
    Equal.cong(Nat,I.Int,n => I.signed(s,n),M.value(r,v),d,e))

def mix.branch(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),c: Cmp,+s: Bool,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys),tx: M.top.ok(xs),ty: M.top.ok(ys),h: O.Order(c,M.value(r,xs),M.value(r,ys))) ->
  {I.to_int(r,B.BigInt.add.mixed(c,s,xs,ys)) == mixed(s,M.value(r,xs),M.value(r,ys)) : I.Int}:
  match c:
    case EQ{}: mixed.eq(s,M.value(r,xs),M.value(r,ys),h)
    case LT{}:
      +a = M.value(r,xs)
      +b = M.value(r,ys)
      +le = N.le_of_lt(a,b,h)
      +result = I.to_int(r,B.BigInt.mk(Bool.not(s),B.Mag.norm(B.Mag.sub(ys,xs,0))))
      +mid = I.signed(Bool.not(s),Nat.sub(b,a))
      Equal.trans(I.Int,result,mid,mixed(s,a,b),mk.sub(r,Bool.not(s),ys,xs,S.norm.diff(r,top,er,cap,fit,pos,ys,xs,dy,dx,tx,le)),
        Equal.sym(I.Int,mixed(s,a,b),mid,mixed.lt(s,a,b,le)))
    case GT{}:
      +a = M.value(r,xs)
      +b = M.value(r,ys)
      +le = N.le_of_lt(b,a,h)
      +result = I.to_int(r,B.BigInt.mk(s,B.Mag.norm(B.Mag.sub(xs,ys,0))))
      +mid = I.signed(s,Nat.sub(a,b))
      Equal.trans(I.Int,result,mid,mixed(s,a,b),mk.sub(r,s,xs,ys,S.norm.diff(r,top,er,cap,fit,pos,xs,ys,dx,dy,ty,le)),
        Equal.sym(I.Int,mixed(s,a,b),mid,mixed.gt(s,a,b,le)))

def mix.runtime(+r: Nat,+top: Nat,+er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),+pos: N.lt(0n,U32.to_nat(10000)),+s: Bool,+xs: M.Limbs,+ys: M.Limbs,
  +dx: M.digits(10000,xs),+dy: M.digits(10000,ys),+tx: M.top.ok(xs),+ty: M.top.ok(ys)) ->
  {I.to_int(r,B.BigInt.add.mixed(B.Mag.cmp(xs,ys),s,xs,ys)) == mixed(s,M.value(r,xs),M.value(r,ys)) : I.Int}:
  mix.branch(r,top,er,cap,fit,pos,B.Mag.cmp(xs,ys),s,xs,ys,dx,dy,tx,ty,
    O.compare(10000,r,er,(%er : N.lt(0n,_); pos),xs,ys,dx,dy,tx,ty))

def same.runtime(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),+s: Bool,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {I.to_int(r,B.BigInt{s,B.Mag.add(xs,ys,0)}) == I.add(I.signed(s,M.value(r,xs)),I.signed(s,M.value(r,ys))) : I.Int}:
  +a = M.value(r,xs)
  +b = M.value(r,ys)
  +sum = Nat.add(a,b)
  +o = M.value(r,B.Mag.add(xs,ys,0))
  Equal.trans(I.Int,I.signed(s,o),I.signed(s,sum),I.add(I.signed(s,a),I.signed(s,b)),
    Equal.cong(Nat,I.Int,n => I.signed(s,n),o,sum,A.limbs(r,top,xs,ys,er,cap,fit,pos,dx,dy)),
    Equal.sym(I.Int,I.add(I.signed(s,a),I.signed(s,b)),I.signed(s,sum),I.same(s,a,b)))

def add.parts(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),sa: Bool,sb: Bool,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys),tx: M.top.ok(xs),ty: M.top.ok(ys)) ->
  {I.to_int(r,B.BigInt.add(B.BigInt{sa,xs},B.BigInt{sb,ys})) == I.add(I.signed(sa,M.value(r,xs)),I.signed(sb,M.value(r,ys))) : I.Int}:
  match sa sb:
    case False{} False{}: same.runtime(r,top,er,cap,fit,pos,False{},xs,ys,dx,dy)
    case True{} True{}: same.runtime(r,top,er,cap,fit,pos,True{},xs,ys,dx,dy)
    case False{} True{}:
      +a = M.value(r,xs)
      +b = M.value(r,ys)
      +dst = I.add(I.signed(False{},a),I.signed(True{},b))
      Equal.trans(I.Int,I.to_int(r,B.BigInt.add.mixed(B.Mag.cmp(xs,ys),False{},xs,ys)),I.diff(a,b),dst,
        mix.runtime(r,top,er,cap,fit,pos,False{},xs,ys,dx,dy,tx,ty),Equal.sym(I.Int,dst,I.diff(a,b),I.mixed_left(a,b)))
    case True{} False{}:
      +a = M.value(r,xs)
      +b = M.value(r,ys)
      +dst = I.add(I.signed(True{},a),I.signed(False{},b))
      Equal.trans(I.Int,I.to_int(r,B.BigInt.add.mixed(B.Mag.cmp(xs,ys),True{},xs,ys)),I.diff(b,a),dst,
        mix.runtime(r,top,er,cap,fit,pos,True{},xs,ys,dx,dy,tx,ty),Equal.sym(I.Int,dst,I.diff(b,a),I.mixed_right(a,b)))

def add(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),+a: B.BigInt,+b: B.BigInt,ca: M.Canonical(a),cb: M.Canonical(b)) ->
  {I.to_int(r,B.BigInt.add(a,b)) == I.add(I.to_int(r,a),I.to_int(r,b)) : I.Int}:
  match a b:
    case B.BigInt{sa,xs} B.BigInt{sb,ys}:
      (dx,tx) = ca
      (dy,ty) = cb
      add.parts(r,top,er,cap,fit,pos,sa,sb,xs,ys,dx,dy,tx,ty)

def neg.canon(+base: U32,+s: Bool,+xs: M.Limbs,c: M.Canon(base,xs)) -> M.canonical_in(base,B.BigInt.mk(s,xs)):
  match xs:
    case Nil{}: c
    case x <> t: c

def neg.ok(+base: U32,+a: B.BigInt,c: M.canonical_in(base,a)) -> M.canonical_in(base,B.BigInt.neg(a)):
  B.BigInt{s,xs} = a
  neg.canon(base,Bool.not(s),xs,c)

def sub(+r: Nat,+top: Nat,er: {U32.to_nat(10000) == r : Nat},cap: {top == L.pow2(32n) : Nat},
  fit: N.le(Nat.mul(2n,r),top),pos: N.lt(0n,U32.to_nat(10000)),+a: B.BigInt,+b: B.BigInt,ca: M.Canonical(a),cb: M.Canonical(b)) ->
  {I.to_int(r,B.BigInt.sub(a,b)) == I.sub(I.to_int(r,a),I.to_int(r,b)) : I.Int}:
  +y = B.BigInt.neg(b)
  +x = I.to_int(r,a)
  +v = I.to_int(r,y)
  +m = I.neg(I.to_int(r,b))
  Equal.trans(I.Int,I.to_int(r,B.BigInt.sub(a,b)),I.add(x,v),I.add(x,m),add(r,top,er,cap,fit,pos,a,y,ca,neg.ok(10000,b,cb)),
    Equal.cong(I.Int,I.Int,n => I.add(x,n),v,m,I.neg.runtime(r,b)))
