import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./signed-model-proof.bend as I
import ./mul-kara-proof.bend as K

def bridge(+r: Nat,+sa: Bool,+sb: Bool,+p: M.Limbs,+a: Nat,+b: Nat,
  mag: {M.value(r,p) == Nat.mul(a,b) : Nat}) ->
  {I.to_int(r,B.BigInt.mk(Bool.xor(sa,sb),p)) == I.mul(I.signed(sa,a),I.signed(sb,b)) : I.Int}:
  +s = Bool.xor(sa,sb)
  +n = Nat.mul(a,b)
  +out = I.to_int(r,B.BigInt.mk(s,p))
  +target = I.mul(I.signed(sa,a),I.signed(sb,b))
  Equal.trans(I.Int,out,I.signed(s,n),target,
    Equal.trans(I.Int,out,I.signed(s,M.value(r,p)),I.signed(s,n),I.mk(r,s,p),
      Equal.cong(Nat,I.Int,v => I.signed(s,v),M.value(r,p),n,mag)),
    Equal.sym(I.Int,target,I.signed(s,n),I.mul.signed(sa,sb,a,b)))

def magnitude(+r: Nat,+top: Nat,env: K.Settings<r,top>,+fuel: Nat,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {M.value(r,B.Mag.kmul(fuel,xs,ys)) == Nat.mul(M.value(r,xs),M.value(r,ys)) : Nat}:
  K.value(r,B.Mag.kmul(fuel,xs,ys),Nat.mul(M.value(r,xs),M.value(r,ys)),K.kmul(r,top,env,fuel,xs,ys,dx,dy))

def shipped(+r: Nat,+top: Nat,env: K.Settings<r,top>,+xs: M.Limbs,+ys: M.Limbs,
  dx: M.digits(10000,xs),dy: M.digits(10000,ys)) ->
  {M.value(r,B.Mag.mul(xs,ys)) == Nat.mul(M.value(r,xs),M.value(r,ys)) : Nat}:
  +k = Nat.div(Nat.min(B.Mag.len(xs),B.Mag.len(ys)),2n)
  magnitude(r,top,env,1n+Nat.min(k,31n),xs,ys,dx,dy)

def mul(+r: Nat,+top: Nat,env: K.Settings<r,top>,+a: B.BigInt,+b: B.BigInt,ca: M.Canonical(a),cb: M.Canonical(b)) ->
  {I.to_int(r,B.BigInt.mul(a,b)) == I.mul(I.to_int(r,a),I.to_int(r,b)) : I.Int}:
  match a b:
    case B.BigInt{sa,+xs} B.BigInt{sb,+ys}:
      (dx,tx) = ca
      (dy,ty) = cb
      +p = B.Mag.mul(xs,ys)
      bridge(r,sa,sb,p,M.value(r,xs),M.value(r,ys),shipped(r,top,env,xs,ys,dx,dy))
