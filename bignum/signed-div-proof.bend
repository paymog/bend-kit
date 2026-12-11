import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./signed-model-proof.bend as I
import ./div-fold-proof.bend as Fold
import ./div-unscale-proof.bend as U
import ./div-magnitude-proof.bend as Mag
import ./mul-kara-proof.bend as K
import ./div-settle-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def law.result(+r: Nat,+a: B.BigInt,+b: B.BigInt,o: Maybe<&1,B.BigInt & B.BigInt>) -> Data:
  match o:
    case None{}: {M.magnitude(r,b) == 0n : Nat}
    case Some{(q,s)}:
      +Sigma<{I.add(I.mul(I.to_int(r,q),I.to_int(r,b)),I.to_int(r,s)) == I.to_int(r,a) : I.Int},
        _ => N.lt(M.magnitude(r,s),M.magnitude(r,b))>

def xor.back(a: Bool,b: Bool) -> {Bool.xor(Bool.xor(a,b),b) == a : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def magnitude.mk(+r: Nat,sign: Bool,+xs: M.Limbs) -> {M.magnitude(r,B.BigInt.mk(sign,xs)) == M.value(r,xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> t: {==}

def back(+s: Bool,+t: Bool,+a: Nat,+b: Nat,+q: Nat,+rem: Nat,e: {Fold.pack(b,q,rem) == a : Nat}) ->
  {I.add(I.mul(I.signed(Bool.xor(s,t),q),I.signed(t,b)),I.signed(s,rem)) == I.signed(s,a) : I.Int}:
  +p = Nat.mul(q,b)
  +s0 = Bool.xor(s,t)
  +m = I.mul(I.signed(s0,q),I.signed(t,b))
  +r = I.signed(s,rem)
  +prod = Equal.trans(I.Int,m,I.signed(Bool.xor(s0,t),p),I.signed(s,p),I.mul.signed(s0,t,q,b),
    Equal.cong(Bool,I.Int,v => I.signed(v,p),Bool.xor(s0,t),s,xor.back(s,t)))
  Equal.trans(I.Int,I.add(m,r),I.add(I.signed(s,p),r),I.signed(s,a),
    Equal.cong(I.Int,I.Int,v => I.add(v,r),m,I.signed(s,p),prod),
    Equal.trans(I.Int,I.add(I.signed(s,p),r),I.signed(s,Nat.add(p,rem)),I.signed(s,a),I.same(s,p,rem),
      Equal.cong(Nat,I.Int,v => I.signed(s,v),Nat.add(p,rem),a,Equal.trans(Nat,Nat.add(p,rem),Fold.pack(b,q,rem),a,N.add_comm(p,rem),e))))

def mk.eq(+r: Nat,+s: Bool,+t: Bool,+bs: M.Limbs,+q: M.Limbs,+u: M.Limbs) ->
  {I.add(I.mul(I.to_int(r,B.BigInt.mk(Bool.xor(s,t),q)),I.signed(t,M.value(r,bs))),I.to_int(r,B.BigInt.mk(s,u))) ==
    I.add(I.mul(I.signed(Bool.xor(s,t),M.value(r,q)),I.signed(t,M.value(r,bs))),I.signed(s,M.value(r,u))) : I.Int}:
  +xor = Bool.xor(s,t)
  +bt = I.signed(t,M.value(r,bs))
  +q0 = I.to_int(r,B.BigInt.mk(xor,q))
  +q1 = I.signed(xor,M.value(r,q))
  +r0 = I.to_int(r,B.BigInt.mk(s,u))
  +r1 = I.signed(s,M.value(r,u))
  Equal.trans(I.Int,I.add(I.mul(q0,bt),r0),I.add(I.mul(q1,bt),r0),I.add(I.mul(q1,bt),r1),
    Equal.cong(I.Int,I.Int,v => I.add(I.mul(v,bt),r0),q0,q1,I.mk(r,xor,q)),
    Equal.cong(I.Int,I.Int,v => I.add(I.mul(q1,bt),v),r0,r1,I.mk(r,s,u)))

def finish(+r: Nat,+s: Bool,+t: Bool,+as: M.Limbs,+bs: M.Limbs,qr: M.Limbs & M.Limbs,
  h: U.Reconstructed<M.value(r,as),M.value(r,bs),M.value(r,S.quotient(qr)),M.value(r,B.Mag.snd(qr))>) ->
  law.result(r,B.BigInt{s,as},B.BigInt{t,bs},Some{B.BigInt.divmod.fin(s,t,qr)}):
  (+q,+u) = qr
  U.Reconstructed{exact,strict} = h
  +a = M.value(r,as)
  +b = M.value(r,bs)
  +qv = M.value(r,q)
  +uv = M.value(r,u)
  +sg = Bool.xor(s,t)
  +qi = I.to_int(r,B.BigInt.mk(sg,q))
  +ui = I.to_int(r,B.BigInt.mk(s,u))
  +bi = I.signed(t,b)
  +mid = I.add(I.mul(I.signed(sg,qv),bi),I.signed(s,uv))
  +re = magnitude.mk(r,s,u)
  (Equal.trans(I.Int,I.add(I.mul(qi,bi),ui),mid,I.signed(s,a),mk.eq(r,s,t,bs,q,u),back(s,t,a,b,qv,uv,exact)),
    (%Equal.sym(Nat,M.magnitude(r,B.BigInt.mk(s,u)),uv,re) : N.lt(_,b); strict))

def law.from.mag(+r: Nat,+s: Bool,+t: Bool,+as: M.Limbs,+bs: M.Limbs,qr: M.Limbs & M.Limbs,h: Mag.result(r,M.value(r,as),M.value(r,bs),qr)) ->
  law.result(r,B.BigInt{s,as},B.BigInt{t,bs},Some{B.BigInt.divmod.fin(s,t,qr)}):
  Mag.Certificate{values,_,_} = h
  finish(r,s,t,as,bs,qr,values)

def prove(+r: Nat,+cap: Nat,+limit: Nat,+half: Nat,env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  even: {r == Nat.mul(2n,half) : Nat},dr: N.lt(0n,r),+a: B.BigInt,+b: B.BigInt,ca: M.Canonical(a),cb: M.Canonical(b)) ->
  law.result(r,a,b,B.BigInt.divmod(a,b)):
  match a b:
    case B.BigInt{sa,as} B.BigInt{sb,Nil{}}: {==}
    case B.BigInt{+sa,+as} B.BigInt{+sb,+h <> +t}:
      (da,ta) = ca
      (db,tb) = cb
      law.from.mag(r,sa,sb,as,h <> t,B.Mag.divmod(as,h <> t),Mag.prove(r,cap,limit,half,env,el,er,even,dr,as,h,t,da,db,tb))
