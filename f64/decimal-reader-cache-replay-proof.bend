import Base
import ./f64.bend as F
import ./decimal-reader-cache-resident-proof.bend as Resident
import ./decimal-reader-fast-interval-proof.bend as I
import ./decimal-reader-cached-accept-proof.bend as Cached
import ./decimal-reader-cached-endpoint-proof.bend as E
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-reader-plan-replay-proof.bend as Plan
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-normalize-proof.bend as Normalize
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-wide-add-proof.bend as Wide
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-grid-proof.bend as Grid
import ../bits/field-proof.bend as Field
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def denominator_pos(+d: Nat,+bias: Nat,dp: N.lt(0n,d)) -> N.lt(0n,E.denominator(d,bias)):
  Grid.mul_pos(d,L.pow2(bias),dp,Field.pow2_pos(bias))

def endpoint_at(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+goal: F.F64,+C: Nat,+D: Nat,
    cfg: Normalize.Constants<base,half,lim>,+dp: N.lt(0n,D),plan: Out.Ready<base,lim,s,C,D,goal>,raw: Raw.Exact<base,e,w,False{},C,D,5235n>) ->
    {F.under(s,e,w,False{}) == goal : F.F64}:
  Plan.replay(base,half,lim,s,C,D,goal,cfg,dp,Plan.prepared(base,lim,s,C,D,goal,dp,plan))(e,w,False{},raw)

def Select(+base: Nat,+lim: Nat,+s: U32,+goal: F.F64,+even: Bool,+r: Nat,+scale: Nat,+mm: Nat,+mp: Nat) -> Type:
  @+C: Nat -> @+D: Nat -> N.lt(0n,D) -> Mid.rational(even,r,scale,mm,mp,C,D) -> Out.Ready<base,lim,s,C,D,goal>

def Both(+base: Nat,+lim: Nat,+s: U32,+goal: F.F64,+even: Bool,+r: Nat,+scale: Nat,+mm: Nat,+mp: Nat) -> Type:
  Select(base,lim,s,goal,even,r,scale,mm,mp) & Select(base,lim,s,goal,even,r,scale,mm,mp)

def endpoint(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+goal: F.F64,+even: Bool,
    +r: Nat,+scale: Nat,+mm: Nat,+mp: Nat,+d: Nat,+cfg: Normalize.Constants<base,half,lim>,dp: N.lt(0n,d),
    inside: I.Resident(even,Nat.mul(r,E.denominator(d,5235n)),Nat.mul(mm,E.denominator(d,5235n)),
      Nat.mul(mp,E.denominator(d,5235n)),Nat.mul(W.rank(w,base),E.step(d,scale,U32.to_nat(e)))),
    plan: @+C: Nat -> @+D: Nat -> N.lt(0n,D) -> Mid.rational(even,r,scale,mm,mp,C,D) -> Out.Ready<base,lim,s,C,D,goal>) ->
    {F.under(s,e,w,False{}) == goal : F.F64}:
  +rank = W.rank(w,base)
  +z = U32.to_nat(e)
  +C = E.numerator(rank,z,d)
  +D = E.denominator(d,5235n)
  +pos = denominator_pos(d,5235n,dp)
  endpoint_at(base,half,lim,s,e,w,goal,C,D,cfg,pos,
    plan(C,D,pos,E.resident(even,r,scale,mm,mp,rank,d,5235n,z,inside)),E.raw(base,e,w,d,5235n))

def lift_accept(+s: U32,+e: U32,+cached: F.Cached,+native: F.Cached,+goal: F.F64,
    eq: {native == cached : F.Cached},p: Accept.Accepted<F.Fast.read.round(s,e,cached),goal>) -> Accept.Accepted<F.Fast.read.round(s,e,native),goal>:
  %Equal.sym(F.Cached,native,cached,eq) : Accept.Accepted<F.Fast.read.round(s,e,_),goal>
  p

def ReplayOne(+base: Nat,+s: U32,+e: U32,+goal: F.F64,+even: Bool,+c: Nat,+lo: Nat,+hi: Nat,+step: Nat,+w: F.W4) -> Type:
  I.Resident(even,c,lo,hi,Nat.mul(W.rank(w,base),step)) -> {F.under(s,e,w,False{}) == goal : F.F64}

def Replays(+base: Nat,+s: U32,+e: U32,+goal: F.F64,+even: Bool,+c: Nat,+lo: Nat,+hi: Nat,+step: Nat) -> Type:
  @+w: F.W4 -> ReplayOne(base,s,e,goal,even,c,lo,hi,step,w) &
    ReplayOne(base,s,e,goal,even,c,lo,hi,step,F.W4.add(w,F.W4{0,0,0,2}))

def finish(+base: Nat,+s: U32,+e: U32,+goal: F.F64,+w: F.W4,+flag: Bool,+native: F.Cached,
    +coef: Nat,+n: Nat,+d: Nat,+k: Nat,+scale: Nat,+common: Nat,+factor: Nat,+unit: Nat,+point: Nat,
    +even: Bool,+m: Nat,+c: Nat,+mm: Nat,+mp: Nat,
    word: {L.pow2(32n) == base : Nat},fit: N.lt(Nat.add(W.rank(w,base),2n),Wide.capacity(base)),
    cell: Cell.ProductCell<Product.block(base),W.rank(w,base),d,Nat.mul(coef,n),flag>,
    lower: N.le(Nat.mul(Nat.mul(k,Product.block(base)),d),Nat.mul(coef,n)),safe: N.le(1n+Nat.mul(2n,factor),k),
    common_pos: N.lt(0n,common),value: {Nat.mul(Nat.mul(coef,n),scale) == Nat.mul(point,common) : Nat},
    stride: {Nat.mul(Nat.mul(Product.block(base),d),scale) == Nat.mul(unit,common) : Nat},
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),ctr: {c == Nat.mul(Nat.double(m),mp) : Nat},
    here: I.Resident(even,c,mm,mp,point),nz: {F.F64.is_zero(goal) == False{} : Bool},
    same: {native == F.Cached{w,flag} : F.Cached},
    rounds: ReplayOne(base,s,e,goal,even,c,mm,mp,unit,w) & ReplayOne(base,s,e,goal,even,c,mm,mp,unit,F.W4.add(w,F.W4{0,0,0,2}))) ->
    Accept.Accepted<F.Fast.read.round(s,e,native),goal>:
  (lo,hi) = rounds
  lift_accept(s,e,F.Cached{w,flag},native,goal,same,
    Cached.accepted(base,s,e,w,flag,goal,coef,n,d,k,scale,common,factor,unit,point,even,m,c,mm,mp,
      word,fit,cell,lower,safe,common_pos,value,stride,width,pos,ctr,here,nz,lo,hi))

def at(+base: Nat,+s: U32,+e: U32,+goal: F.F64,+native: F.Cached,
    +C: Nat,+D: Nat,+r: Nat,+S: Nat,+mm: Nat,+mp: Nat,+m: Nat,+even: Bool,+factor: Nat,
    +coef: Nat,+n: Nat,+d: Nat,+scale: Nat,+common: Nat,+k: Nat,+lift: Nat,
    word: {L.pow2(32n) == base : Nat},
    p: Product.CachedCell<base,Nat.mul(coef,n),d,native>,
    dp: N.lt(0n,D),+fp: N.lt(0n,L.pow2(lift)),mp_pos: N.lt(0n,mp),center: {r == Nat.mul(Nat.double(m),mp) : Nat},
    width: N.lt(1n+Nat.double(m),factor),inside: Mid.rational(even,r,S,mm,mp,C,D),
    nz: {F.F64.is_zero(goal) == False{} : Bool},common_pos: N.lt(0n,common),
    lower: N.le(Nat.mul(Nat.mul(k,Product.block(base)),d),Nat.mul(coef,n)),safe: N.le(1n+Nat.mul(2n,factor),k),
    value: {Nat.mul(Nat.mul(coef,n),scale) == Nat.mul(Nat.mul(C,Nat.mul(S,L.pow2(lift))),common) : Nat},
    stride: {Nat.mul(Nat.mul(Product.block(base),d),scale) == Nat.mul(E.step(D,S,U32.to_nat(e)),common) : Nat},
    round: Replays(base,s,e,goal,even,Nat.mul(r,E.denominator(D,lift)),Nat.mul(mm,E.denominator(D,lift)),Nat.mul(mp,E.denominator(D,lift)),E.step(D,S,U32.to_nat(e)))) ->
    Accept.Accepted<F.Fast.read.round(s,e,native),goal>:
  Product.Certified{+w,+flag,same,fit,cell} = p
  +unit = E.step(D,S,U32.to_nat(e))
  +f = L.pow2(lift)
  +den = E.denominator(D,lift)
  +point = Nat.mul(C,Nat.mul(S,f))
  +pos : N.lt(0n,Nat.mul(mp,den)) = Grid.mul_pos(mp,den,mp_pos,Grid.mul_pos(D,f,dp,fp))
  +ctr : {Nat.mul(r,den) == Nat.mul(Nat.double(m),Nat.mul(mp,den)) : Nat} = Resident.center(r,Nat.double(m),mp,den,center)
  here : I.Resident(even,Nat.mul(r,den),Nat.mul(mm,den),Nat.mul(mp,den),point) = Resident.exact(even,r,S,mm,mp,C,D,f,fp,inside)
  finish(base,s,e,goal,w,flag,native,coef,n,d,k,scale,common,factor,unit,point,even,m,Nat.mul(r,den),Nat.mul(mm,den),Nat.mul(mp,den),
    word,fit,cell,lower,safe,common_pos,value,stride,width,pos,ctr,here,nz,same,round(w))

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+goal: F.F64,+native: F.Cached,
    +C: Nat,+D: Nat,+r: Nat,+S: Nat,+mm: Nat,+mp: Nat,+m: Nat,+even: Bool,+factor: Nat,
    +coef: Nat,+n: Nat,+d: Nat,+scale: Nat,+common: Nat,+k: Nat,
    +cfg: Normalize.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},
    p: Product.CachedCell<base,Nat.mul(coef,n),d,native>,
    +dp: N.lt(0n,D),mp_pos: N.lt(0n,mp),center: {r == Nat.mul(Nat.double(m),mp) : Nat},
    width: N.lt(1n+Nat.double(m),factor),inside: Mid.rational(even,r,S,mm,mp,C,D),
    nz: {F.F64.is_zero(goal) == False{} : Bool},common_pos: N.lt(0n,common),
    lower: N.le(Nat.mul(Nat.mul(k,Product.block(base)),d),Nat.mul(coef,n)),safe: N.le(1n+Nat.mul(2n,factor),k),
    value: {Nat.mul(Nat.mul(coef,n),scale) == Nat.mul(Nat.mul(C,Nat.mul(S,L.pow2(5235n))),common) : Nat},
    stride: {Nat.mul(Nat.mul(Product.block(base),d),scale) == Nat.mul(E.step(D,S,U32.to_nat(e)),common) : Nat},
    plans: Both(base,lim,s,goal,even,r,S,mm,mp)) ->
    Accept.Accepted<F.Fast.read.round(s,e,native),goal>:
  (left,right) = plans
  at(base,s,e,goal,native,C,D,r,S,mm,mp,m,even,factor,coef,n,d,scale,common,k,5235n,
    word,p,dp,Field.pow2_pos(5235n),mp_pos,center,width,inside,nz,common_pos,lower,safe,value,stride,
    +w => (x => endpoint(base,half,lim,s,e,w,goal,even,r,S,mm,mp,D,cfg,dp,x,left),
      x => endpoint(base,half,lim,s,e,F.W4.add(w,F.W4{0,0,0,2}),goal,even,r,S,mm,mp,D,cfg,dp,x,right)))
