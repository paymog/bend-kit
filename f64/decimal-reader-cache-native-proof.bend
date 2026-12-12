import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-cache-edges.bend as Edge
import ./decimal-cache-edge-proof.bend as B
import ./decimal-cache-narrow-proof.bend as Table
import ./decimal-cache-lookup-proof.bend as Lookup
import ./decimal-cache-leading-proof.bend as Leading
import ./decimal-cache-scale-proof.bend as TableScale
import ./decimal-cache-seed-proof.bend as CacheSeed
import ./decimal-reader-config-proof.bend as Config
import ./decimal-reader-cache-product-proof.bend as Product
import ./decimal-fast-cache-product-proof.bend as Fast
import ./decimal-reader-fast-range-proof.bend as Range
import ./decimal-reader-fast-index-proof.bend as Index
import ./decimal-reader-cache-scale-proof.bend as Scale
import ./decimal-reader-cache-replay-proof.bend as Replay
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-reader-cached-endpoint-proof.bend as Endpoint
import ./decimal-reader-cache-bound-proof.bend as Bounds
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-round-cell-proof.bend as Round
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-normalize-proof.bend as Norm
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-add-proof.bend as Add
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def product(+base: Nat,+cap: Nat,+x: F.W2,+p: P.Power,+c: Nat,+d: Nat,+n: Nat,
    add: Add.Radix<base,cap>,cp: N.lt(0n,cap),pos: N.lt(0n,c),dp: N.lt(0n,d),
    +rank: {W2.rank(cap,x) == c : Nat},cell: Table.TableCell<W4.rank(B.w4(p),cap),d,n,Edge.exact(p)>) -> Fast.CachedCell<cap,Nat.mul(c,n),d,F.Fast.mul(x,p)>:
  %rank : Fast.CachedCell<cap,Nat.mul(_,n),d,F.Fast.mul(x,p)>
  Fast.native(base,cap,x,p,d,n,add,cp,(%Equal.sym(Nat,W2.rank(cap,x),c,rank) : N.lt(0n,_); pos),dp,Product.at(cap,p,d,n,cell))

def safe_at(+p: Nat,+q: Nat,+f: Nat,ef: {L.pow2(p) == f : Nat},ord: N.lt(1n+p,q)) -> N.le(1n+Nat.mul(2n,f),L.pow2(q)):
  %ef : N.le(1n+Nat.mul(2n,_),L.pow2(q))
  %Equal.sym(Nat,Nat.mul(2n,L.pow2(p)),L.pow2(1n+p),Round.twice(L.pow2(p))) : N.le(1n+_,L.pow2(q))
  N.succ_le_of_lt(L.pow2(1n+p),L.pow2(q),Field.pow2_lt(1n+p,q,ord))

def mantissa_rank(+c: Nat,+k: Nat,+b: Nat,+r: Nat,+d: Nat,+n: Nat,
    same: {Nat.mul(k,b) == L.pow2(127n) : Nat},rank: N.le(L.pow2(127n),r),lower: N.le(Nat.mul(r,d),n),cp: N.lt(0n,c)) ->
    N.le(Nat.mul(Nat.mul(k,b),d),Nat.mul(c,n)):
  Range.lower_product(k,b,r,d,n,c,(%Equal.sym(Nat,Nat.mul(k,b),L.pow2(127n),same) : N.le(_,r); rank),lower,N.succ_le_of_lt(0n,c,cp))

def scaled_value(+coef: Nat,+i: Nat,+K: Nat,+C: Nat,+D: Nat,+T0: Nat,+S: Nat,+j: Nat,+bias: Nat,
    decimal: {Nat.mul(Nat.mul(coef,Nat.pow(10n,i)),D) == Nat.mul(C,T0) : Nat},binary: {Nat.mul(K,j) == bias : Nat}) ->
    {Nat.mul(Nat.mul(coef,TableScale.num(K,i)),Nat.mul(D,Nat.mul(S,j))) == Nat.mul(Nat.mul(C,Nat.mul(S,bias)),T0) : Nat}:
  Scale.value(coef,Nat.pow(10n,i),K,C,D,T0,S,j,bias,decimal,binary)

def scaled_stride(+cap: Nat,+e: Nat,+D: Nat,+T0: Nat,+S: Nat,+j: Nat,+native: Nat,
    binary: {Nat.mul(Nat.mul(Fast.block(cap),L.pow2(e)),j) == L.pow2(native) : Nat}) ->
    {Nat.mul(Nat.mul(Fast.block(cap),TableScale.den(T0,e)),Nat.mul(D,Nat.mul(S,j))) == Nat.mul(Endpoint.step(D,S,native),T0) : Nat}:
  Scale.stride(Fast.block(cap),L.pow2(e),D,T0,S,j,L.pow2(native),binary)

def at(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+s: U32,+goal: F.F64,+x: F.W2,+p: P.Power,+i: Nat,+coef: Nat,
    +C: Nat,+D: Nat,+r: Nat,+m: Nat,+S: Nat,+mm: Nat,+mp: Nat,+even: Bool,+T0: Nat,+K: Nat,
    cfg: Config.ReaderConfig<base,cap,half,lim,bias>,+common_pos: N.lt(0n,T0),+key: {L.pow2(2048n) == K : Nat},
    limit: N.le(i,700n),+coef_pos: N.lt(0n,coef),x_rank: {W2.rank(cap,x) == coef : Nat},
    verified: Lookup.Verified(cap,T0,K,i,p),+dp: N.lt(0n,D),mp_pos: N.lt(0n,mp),
    center: {r == Nat.mul(Nat.double(m),mp) : Nat},width: N.lt(m,L.pow2(53n)),
    inside: Mid.rational(even,r,S,mm,mp,C,D),nz: {F.F64.is_zero(goal) == False{} : Bool},
    decimal: {Nat.mul(Nat.mul(coef,Nat.pow(10n,i)),D) == Nat.mul(C,T0) : Nat},
    plan: Replay.Both(cap,lim,s,goal,even,r,S,mm,mp)) ->
    Accept.Accepted<F.Fast.read.round(s,U32.add(Edge.exp(p),3251),F.Fast.mul(x,p)),goal>:
  Config.ReaderConfig{normal,grid,negative,positive,fix,table,fast,+full,cube,room,+word,radix,five,bp,cp} = cfg
  (cell,lead) = verified
  Table.TableCell{+lower,upper,flag} = cell
  +ew = Edge.exp(p)
  +e = U32.to_nat(ew)
  +scaled = TableScale.den(T0,e)
  +n = TableScale.num(K,i)
  +rank = W4.rank(B.w4(p),cap)
  +cube0 = Norm.power_at(96n,Wide.cube(cap),Nat.mul(Nat.mul(cap,cap),cap),cube,{==})
  +low = Leading.exact(cap,31n,96n,127n,p,cube0,CacheSeed.zero_hi(),{==},lead)
  +pow_pos = Grid.mul_pos(L.pow2(e),T0,Field.pow2_pos(e),common_pos)
  +k = L.pow2(63n)
  +f = L.pow2(56n)
  +j = L.pow2(3187n)
  +block = Norm.power_at(64n,Wide.square(cap),Fast.block(cap),full,{==})
  +literal_pow = Config.power_product(63n,64n,127n,k,Fast.block(cap),{==},block,{==})
  +tight = N.mul_le_mul_right(i,700n,10n,limit)
  +cap_i = N.le_trans(Nat.mul(i,10n),7000n,Nat.mul(3n,2334n),tight,Config.nat_le_at(7000,7002,7000n,Nat.mul(3n,2334n),{==},{==},{==}))
  +e_bound = Range.exponent_bound(e,i,rank,T0,K,2334n,2048n,4382n,lower,
    N.le_trans(1n,L.pow2(127n),rank,N.succ_le_of_lt(0n,L.pow2(127n),Field.pow2_pos(127n)),low),
    N.succ_le_of_lt(0n,T0,common_pos),key,cap_i,{==})
  +add_room = N.lt_of_le_of_lt(Nat.add(e,3251n),7633n,cap,N.add_le_add_right(e,4382n,3251n,e_bound),Config.natural_room(cap,7633,7633n,word,{==}))
  +e_sum = Index.lift(ew,3251,64n,3187n,cap,word,add_room,{==})
  +out = U32.add(ew,3251)
  Replay.exact(cap,half,lim,s,out,goal,F.Fast.mul(x,p),C,D,r,S,mm,mp,m,even,f,coef,n,scaled,Nat.mul(D,Nat.mul(S,j)),T0,k,normal,word,
    product(base,cap,x,p,coef,scaled,n,fast,cp,coef_pos,pow_pos,x_rank,Table.TableCell{lower,upper,flag}),dp,mp_pos,center,
    Bounds.window_room(m,53n,56n,f,width,{==},{==}),inside,nz,common_pos,
    mantissa_rank(coef,k,Fast.block(cap),rank,scaled,n,Equal.sym(Nat,L.pow2(127n),Nat.mul(k,Fast.block(cap)),literal_pow),low,lower,coef_pos),
    safe_at(56n,63n,f,{==},{==}),
    scaled_value(coef,i,K,C,D,T0,S,j,L.pow2(5235n),decimal,
      Equal.sym(Nat,L.pow2(5235n),Nat.mul(K,j),Config.power_product(2048n,3187n,5235n,K,j,key,{==},{==}))),
    scaled_stride(cap,e,D,T0,S,j,U32.to_nat(out),
      (%block : {Nat.mul(Nat.mul(_,L.pow2(e)),j) == L.pow2(U32.to_nat(out)) : Nat}; Scale.binary_stride(64n,e,3187n,U32.to_nat(out),e_sum))),plan)
