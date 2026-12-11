import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./div-magnitude-proof.bend as Div
import ./div-unscale-proof.bend as U
import ./div-fold-proof.bend as Fold
import ./norm-top-proof.bend as Disjoint
import ./limb-injective-proof.bend as Inject
import ./mul-kara-proof.bend as K
import ./text-bigint-proof.bend as Text
import bend-mathlib@0.8.0.0/nat.bend as N

def one() -> M.Limbs: 1 <> Nil{}

def value.one(+r: Nat) -> {M.value(r,one()) == 1n : Nat}:
  Equal.cong(Nat,Nat,v => Nat.add(1n,v),Nat.mul(r,0n),0n,N.mul_zero(r))

def unit.arithmetic(+a: Nat,+b: Nat,+q: Nat,+r: Nat,+e: {b == 1n : Nat},eq: {Fold.pack(b,q,r) == a : Nat},h: N.lt(r,b)) ->
  +Sigma<{q == a : Nat},_ => {r == 0n : Nat}>:
  +exact : {Fold.pack(1n,q,r) == a : Nat} = (%e : {Fold.pack(_,q,r) == a : Nat}; eq)
  +strict : N.lt(r,1n) = (%e : N.lt(r,_); h)
  +zero = N.le_zero_eq(r,N.le_of_lt_succ(r,0n,strict))
  +mid = Fold.pack(1n,q,r)
  +z = Equal.cong(Nat,Nat,v => Fold.pack(1n,q,v),r,0n,zero)
  +qe = Equal.trans(Nat,q,Fold.pack(1n,q,0n),a,Equal.sym(Nat,Fold.pack(1n,q,0n),q,
    Equal.trans(Nat,Fold.pack(1n,q,0n),Nat.mul(q,1n),q,N.zero_add(Nat.mul(q,1n)),N.mul_one(q))),
    Equal.trans(Nat,Fold.pack(1n,q,0n),mid,a,Equal.sym(Nat,mid,Fold.pack(1n,q,0n),z),exact))
  (qe,zero)

def unit.result(+a: Nat,+b: Nat,+q: Nat,+r: Nat,e: {b == 1n : Nat},h: U.Reconstructed<a,b,q,r>) ->
  +Sigma<{q == a : Nat},_ => {r == 0n : Nat}>:
  U.Reconstructed{exact,strict} = h
  unit.arithmetic(a,b,q,r,e,exact,strict)

def same.out(+a: M.Limbs,+q: M.Limbs,+s: M.Limbs,qeq: {q == a : M.Limbs},seq: {s == Nil{} : M.Limbs}) ->
  {(q,s) == (a,Nil{}) : M.Limbs & M.Limbs}:
  Equal.trans(M.Limbs & M.Limbs,(q,s),(a,s),(a,Nil{}),
    Equal.cong(M.Limbs,M.Limbs & M.Limbs,v => (v,s),q,a,qeq),
    Equal.cong(M.Limbs,M.Limbs & M.Limbs,v => (a,v),s,Nil{},seq))

def certificate.same(+r: Nat,+as: M.Limbs,+q: M.Limbs,+s: M.Limbs,rad: {U32.to_nat(10000) == r : Nat},+pos: N.lt(0n,r),
  da: M.digits(10000,as),ta: M.top.ok(as),dq: M.digits(10000,q),tq: M.top.ok(q),ts: M.top.ok(s),
  eq: +Sigma<{M.value(r,q) == M.value(r,as) : Nat},_ => {M.value(r,s) == 0n : Nat}>) -> {(q,s) == (as,Nil{}) : M.Limbs & M.Limbs}:
  (qn,sn) = eq
  same.out(as,q,s,Inject.inject(10000,r,q,as,rad,pos,dq,da,tq,ta,qn),Inject.zero(r,s,pos,ts,sn))

def certificate(+r: Nat,+as: M.Limbs,qr: M.Limbs & M.Limbs,rad: {U32.to_nat(10000) == r : Nat},pos: N.lt(0n,r),
  ca: M.Canon(10000,as),h: Div.result(r,M.value(r,as),M.value(r,one()),qr)) -> {qr == (as,Nil{}) : M.Limbs & M.Limbs}:
  (+q,+s) = qr
  (da,ta) = ca
  Div.Certificate{vals,canon,ts} = h
  (dq,tq) = canon
  certificate.same(r,as,q,s,rad,pos,da,ta,dq,tq,ts,unit.result(M.value(r,as),M.value(r,one()),M.value(r,q),M.value(r,s),value.one(r),vals))

def rad(+r: Nat,+cap: Nat,k: K.Settings<r,cap>) -> {U32.to_nat(10000) == r : Nat}:
  K.Settings{e,_,_,_,_,_} = k
  e

def magnitude(+r: Nat,+cap: Nat,+limit: Nat,+half: Nat,+env: K.Settings<r,cap>,el: {U32.to_nat(9999) == limit : Nat},er: {r == 1n+limit : Nat},
  even: {r == Nat.mul(2n,half) : Nat},+pos: N.lt(0n,r),+a: M.Limbs,ca: M.Canon(10000,a)) ->
  {B.Mag.divmod(a,one()) == (a,Nil{}) : M.Limbs & M.Limbs}:
  (+da,ta) = ca
  certificate(r,a,B.Mag.divmod(a,one()),rad(r,cap,env),pos,(da,ta),Div.prove(r,cap,limit,half,env,el,er,even,pos,a,1,Nil{},da,({==},Unit{}),{==}))

def box.sign(sign: Bool,xs: M.Limbs,h: Text.sign.ok(B.BigInt{sign,xs})) ->
  {Some{B.BigInt.divmod.fin(sign,False{},(xs,Nil{}))} == Some{(B.BigInt{sign,xs},B.BigInt.zero())} : Maybe<&1,B.BigInt & B.BigInt>}:
  match sign xs:
    case False{} Nil{}: {==}
    case False{} x <> t: {==}
    case True{} x <> t: {==}
    case True{} Nil{}:
      Empty.absurd({Some{(B.BigInt.zero(),B.BigInt.zero())} == Some{(B.BigInt{True{},Nil{}},B.BigInt.zero())} : Maybe<&1,B.BigInt & B.BigInt>},Disjoint.contradiction(h))

def signed(+sign: Bool,+xs: M.Limbs,e: {B.Mag.divmod(xs,one()) == (xs,Nil{}) : M.Limbs & M.Limbs},h: Text.sign.ok(B.BigInt{sign,xs})) ->
  {B.BigInt.divmod(B.BigInt{sign,xs},B.BigInt.one()) == Some{(B.BigInt{sign,xs},B.BigInt.zero())} : Maybe<&1,B.BigInt & B.BigInt>}:
  Equal.trans(Maybe<&1,B.BigInt & B.BigInt>,B.BigInt.divmod(B.BigInt{sign,xs},B.BigInt.one()),
    Some{B.BigInt.divmod.fin(sign,False{},(xs,Nil{}))},Some{(B.BigInt{sign,xs},B.BigInt.zero())},
    Equal.cong(M.Limbs & M.Limbs,Maybe<&1,B.BigInt & B.BigInt>,v => Some{B.BigInt.divmod.fin(sign,False{},v)},B.Mag.divmod(xs,one()),(xs,Nil{}),e),box.sign(sign,xs,h))
