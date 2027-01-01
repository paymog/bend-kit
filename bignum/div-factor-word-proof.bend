import Base
import ./bigint.bend as B
import ./magnitude-proof.bend as M
import ./mul-kara-proof.bend as K
import ./add-limbs-proof.bend as A
import ./div-scale-proof.bend as Scale
import ./div-normal-factor-proof.bend as Factor
import ./div-length-proof.bend as Length
import ./div-step-proof.bend as Step
import ./order-proof.bend as O
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word.in(+base: U32,+b: M.Limbs) -> U32:
  U32.div(base,U32.add(B.Mag.top(b),1))

def word(+b: M.Limbs) -> U32:
  word.in(10000,b)

def cap.room(+r: Nat,+cap: Nat,env: K.Settings<r,cap>,pr: N.lt(0n,r)) -> N.lt(r,cap):
  K.Settings{_,_,add,_,_,_} = env
  +double = Nat.mul(2n,r)
  +then = Scale.lt.right(r,Nat.add(r,r),double,Equal.sym(Nat,double,Nat.add(r,r),A.twice(r)),A.add.pos(r,r,pr))
  N.lt_of_lt_of_le(r,double,cap,then,add)

def proof(+base: U32,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+b: M.Limbs,er: {U32.to_nat(base) == r : Nat},
  pr: N.lt(0n,r),vroom: N.lt(U32.to_nat(B.Mag.top(b)),r)) ->
  {U32.to_nat(word.in(base,b)) == Nat.div(r,1n+U32.to_nat(B.Mag.top(b))) : Nat}:
  K.Settings{_,ec,_,_,_,_} = env
  +v = B.Mag.top(b)
  +vn = U32.to_nat(v)
  +d = U32.add(v,1)
  +n = U32.to_nat(base)
  +dn = U32.to_nat(d)
  +x : Nat = 1n+vn
  +sum = Nat.add(vn,1n)
  +lt = N.lt_of_le_of_lt(x,r,cap,N.succ_le_of_lt(vn,r,vroom),cap.room(r,cap,env,pr))
  +no_wrap : N.lt(sum,cap) = (%Equal.sym(Nat,sum,x,A.add_one(vn)) : N.lt(_,cap); lt)
  +d_eq = Equal.trans(Nat,dn,sum,x,A.plus.exact(v,1,cap,ec,no_wrap),A.add_one(vn))
  +dp : N.lt(0n,dn) = (%Equal.sym(Nat,dn,x,d_eq) : N.lt(0n,_); {==})
  Equal.trans(Nat,U32.to_nat(word.in(base,b)),Nat.div(n,dn),Nat.div(r,x),L.u32_div_nat(base,d,dp),
    Equal.trans(Nat,Nat.div(n,dn),Nat.div(r,dn),Nat.div(r,x),Equal.cong(Nat,Nat,t => Nat.div(t,dn),n,r,er),
      Equal.cong(Nat,Nat,t => Nat.div(r,t),dn,x,d_eq)))

type FactorInfo<-r: Nat,-v: Nat,-w: Nat> is Data:
  FactorInfo{eq: {w == Nat.div(r,1n+v) : Nat},positive: N.lt(0n,w),room: N.lt(w,r)}

def bounds(+r: Nat,+v: Nat,+w: Nat,pr: N.lt(0n,r),hv: N.lt(0n,v),+room: N.lt(v,r),+e: {w == Nat.div(r,1n+v) : Nat}) ->
  FactorInfo<r,v,w>:
  +f = Nat.div(r,1n+v)
  +pf : N.lt(0n,w) = Scale.lt.right(0n,f,w,Equal.sym(Nat,w,f,e),Factor.factor.pos(r,v,room))
  +rf : N.lt(w,r) = (%Equal.sym(Nat,w,f,e) : N.lt(_,r); Factor.factor.room(r,v,pr,hv))
  FactorInfo{e,pf,rf}

def factor.in(+base: U32,+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+b: M.Limbs,+k: Nat,eb: {B.Mag.len(b) == 1n+k : Nat},
  +er: {U32.to_nat(base) == r : Nat},pos: N.lt(0n,U32.to_nat(base)),
  +pr: N.lt(0n,r),db: M.digits(base,b),tb: M.top.ok(b)) -> FactorInfo<r,U32.to_nat(B.Mag.top(b)),U32.to_nat(word.in(base,b))>:
  +v = U32.to_nat(B.Mag.top(b))
  +hv = Length.top.nonzero(b,k,eb,tb)
  +room = O.digit(base,r,B.Mag.top(b),er,Length.top.valid(base,b,pos,db))
  bounds(r,v,U32.to_nat(word.in(base,b)),pr,hv,room,proof(base,r,cap,env,b,er,pr,room))

def factor(+r: Nat,+cap: Nat,+env: K.Settings<r,cap>,+b: M.Limbs,+k: Nat,eb: {B.Mag.len(b) == 1n+k : Nat},
  pr: N.lt(0n,r),db: M.digits(10000,b),tb: M.top.ok(b)) -> FactorInfo<r,U32.to_nat(B.Mag.top(b)),U32.to_nat(word(b))>:
  factor.in(10000,r,cap,env,b,k,eb,Step.radix(r,cap,env),K.positive(r,cap,env),pr,db,tb)
