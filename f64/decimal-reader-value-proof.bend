import Base
import ./f64.bend as F
import ./decimal-reader-config-proof.bend as Config
import ./decimal-reader-target-grid-proof.bend as Target
import ./decimal-reader-target-radix-proof.bend as Grid
import ./decimal-reader-cache-replay-proof.bend as Cache
import ./decimal-reader-target-cache-proof.bend as Model
import ./decimal-reader-target-zero-proof.bend as Zero
import ./decimal-reader-target-seed-proof.bend as SeedAt
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-reader-plan-replay-proof.bend as Replay
import ./decimal-reader-plan-magnitude-proof.bend as Magnitude
import ./decimal-reader-ready-plan-proof.bend as Ready
import ./decimal-reader-value-join-proof.bend as Join
import ./decimal-render-significant-proof.bend as Width
import ./decimal-reader-scanner-fast-proof.bend as Fast
import ./decimal-reader-scanner-slow-proof.bend as Slow
import ./decimal-reader-fast-index-proof.bend as Index
import ./decimal-reader-fast-range-proof.bend as Range
import ./decimal-reader-scanner-width-proof.bend as Count
import ./decimal-reader-scanner-ratio-proof.bend as Rat
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-print-scale-proof.bend as Scale
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-render-balance-proof.bend as Dec
import ./decimal-positive-cut-proof.bend as Power
import ./decimal-power-comparison-proof.bend as Log
import ./decimal-reader-left-proof.bend as Binary
import ./decimal-div-proof.bend as Copy
import ./decimal-order-proof.bend as Canon
import ./decimal-limb-proof.bend as Big
import ./decimal-printer-offset-proof.bend as Offset
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def from_model(+old: Scale.Ratio,+new: Scale.Ratio,+even: Bool,+C: Nat,+D: Nat,eq: {old == new : Scale.Ratio},inside: Mid.rational_at(even,new,C,D)) ->
    Mid.rational_at(even,old,C,D):
  %Equal.sym(Scale.Ratio,old,new,eq) : Mid.rational_at(even,_,C,D)
  inside

def copy_at(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+C: Nat,+D: Nat,p: Mid.rational(even,r,s,mm,mp,C,D)) ->
    Mid.rational(even,r,s,mm,mp,C,D) & Mid.rational(even,r,s,mm,mp,C,D):
  (+lo,+hi) = p
  ((lo,hi),(lo,hi))

def copies(v: Scale.Ratio,+even: Bool,+C: Nat,+D: Nat,p: Mid.rational_at(even,v,C,D)) ->
    Mid.rational_at(even,v,C,D) & Mid.rational_at(even,v,C,D):
  match v:
    case Scale.Ratio{r,s,mp,mm}: copy_at(even,r,s,mm,mp,C,D,p)

def select(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+m: Nat,+a: Nat,+q: Nat,+t: Nat,
    grid: Grid.Radix<base,cap,half,lim>,valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},
    nz: {Packed.zero(h,l) == False{} : Bool},eq: {SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)) == Seed.model(m,a,q,t) : Scale.Ratio}) ->
    Cache.Select(cap,lim,Bits.sign(h),F.F64{h,l},Packed.parity(l),Nat.mul(m,L.pow2(Nat.add(Nat.add(a,t),1n))),
      L.pow2(Nat.add(q,1n)),L.pow2(a),L.pow2(Nat.add(a,t))):
  +C => +D => dp => mid => Target.exact(base,cap,half,lim,h,l,C,D,grid,valid,nz,dp,
    from_model(SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Seed.model(m,a,q,t),Packed.parity(l),C,D,eq,mid))

def eligible(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+h: U32,+l: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+T0: Nat,+K: Nat,
    +m: Nat,+a: Nat,+q: Nat,+t: Nat,+cfg: Config.ReaderConfig<base,cap,half,lim,bias>,common: {Nat.pow(10n,350n) == T0 : Nat},key: {L.pow2(2048n) == K : Nat},tp: N.lt(0n,T0),
    +valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},+nz: {Packed.zero(h,l) == False{} : Bool},
    +eq: {SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)) == Seed.model(m,a,q,t) : Scale.Ratio},
    fit: N.lt(m,L.pow2(53n)),digits: Count.Digits<Big.value(base,d),nd>,pos: N.lt(0n,Big.value(base,d)),limbs: Big.limbs(d,base),
    +dp: N.lt(0n,Rat.denominator(eb,1073741824)), inside: Mid.rational_at(Packed.parity(l),Seed.model(m,a,q,t),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824))) ->
    Accept.Accepted<F.Fast.read(Join.elig(nd,eb),Bits.sign(h),d,eb),F.F64{h,l}>:
  Config.ReaderConfig{normal,+grid,negative,positive,fix,table,fast,full,cube,room,word,radix,five,bp,cp} = cfg
  +j = Nat.add(a,t)
  +r = Nat.mul(m,L.pow2(Nat.add(j,1n)))
  +S = L.pow2(Nat.add(q,1n))
  +mm = L.pow2(a)
  +mp = L.pow2(j)
  +even = Packed.parity(l)
  +s = Bits.sign(h)
  +x : F.F64 = F.F64{h,l}
  Join.fast(Join.elig(nd,eb),s,d,nd,eb,x,
    p => Fast.through(base,cap,half,lim,bias,s,d,nd,eb,x,r,m,S,mm,mp,T0,K,even,cfg,common,key,tp,Range.range(nd,eb,p),digits,pos,limbs,dp,
      Field.pow2_pos(j),Model.center(m,j),fit,inside,Zero.exact(h,l,nz),
      (select(base,cap,half,lim,h,l,m,a,q,t,grid,valid,nz,eq),select(base,cap,half,lim,h,l,m,a,q,t,grid,valid,nz,eq))),{==})

def coefficient_bound() -> N.le(Nat.pow(10n,20n),L.pow2(1392n)):
  N.le_trans(Nat.pow(10n,20n),L.pow2(67n),L.pow2(1392n),Log.lo(20n,67n,{==}),
    Binary.power_le(True{},67n,1392n,{==},{==}))

def with_plan(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+h: U32,+l: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+T0: Nat,+K: Nat,
    +cfg: Config.ReaderConfig<base,cap,half,lim,bias>,common: {Nat.pow(10n,350n) == T0 : Nat},key: {L.pow2(2048n) == K : Nat},tp: N.lt(0n,T0),
    +valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},+nz: {Packed.zero(h,l) == False{} : Bool},
    +dp: N.lt(0n,Rat.denominator(eb,1073741824)),width: Width.Counted<Big.value(base,d),nd,20n>,
    can: Canon.canonical(d,base) & Canon.canonical(d,base) & Big.limbs(d,base),
    ready: Magnitude.Prepared<cap,lim,Bits.sign(h),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824),F.F64{h,l}>,
    model: Model.Model<base,h,l>,inside: Mid.rational_at(Packed.parity(l),SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824))) ->
    {F.Rd.value(Bits.sign(h),d,nd,eb) == F.F64{h,l} : F.F64}:
  Config.ReaderConfig{normal,grid,negative,positive,+fix,table,fast,full,cube,room,word,radix,five,bp,cp} = cfg
  (a0,b0,limbs) = can
  Magnitude.Certified{plan,+num_pos,+lower,+upper} = ready
  Model.Baked{+m,+a,+q,+t,fit,+eq} = model
  +c = Big.value(base,d)
  +C = Rat.numerator(c,eb,1073741824)
  +D = Rat.denominator(eb,1073741824)
  +even = Packed.parity(l)
  +s = Bits.sign(h)
  +x : F.F64 = F.F64{h,l}
  +pos = Count.nonzero(c,eb,1073741824,num_pos)
  +digits = Count.exact(c,nd,pos,width)
  Join.exact(s,d,nd,eb,x,
    eligible(base,cap,half,lim,bias,h,l,d,nd,eb,T0,K,m,a,q,t,cfg,common,key,tp,valid,nz,eq,fit,digits,pos,limbs,dp,
      Seed.inside(SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),even,m,C,D,a,q,t,eq,inside)),
    u => Slow.branch(U32.is_ge(eb,1073741824),base,cap,half,lim,bias,s,d,nd,eb,x,cfg,{==},
      Config.word_le(1073741500,1073741824,{==}),Index.span(1073741500,1073741824,324n,Config.word_le(1073741500,1073741824,{==}),{==}),
      Index.span(1073741824,1073742134,310n,Config.word_le(1073741824,1073742134,{==}),{==}),
      coefficient_bound(),Log.hi(1075n,325n,base,cap,fix,{==}),Log.hi(1024n,310n,base,cap,fix,{==}),digits,pos,a0,lower,upper,
      Replay.replay(cap,half,lim,s,C,D,x,normal,dp,Magnitude.Certified{plan,num_pos,lower,upper})))

def inputs(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+h: U32,+l: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+T0: Nat,+K: Nat,
    +cfg: Config.ReaderConfig<base,cap,half,lim,bias>,common: {Nat.pow(10n,350n) == T0 : Nat},key: {L.pow2(2048n) == K : Nat},tp: N.lt(0n,T0),
    +valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},+nz: {Packed.zero(h,l) == False{} : Bool},
    +dp: N.lt(0n,Rat.denominator(eb,1073741824)),width: Width.Counted<Big.value(base,d),nd,20n>,
    can: Canon.canonical(d,base),
    proofs: Mid.rational_at(Packed.parity(l),SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824)) &
      Mid.rational_at(Packed.parity(l),SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824))) ->
    {F.Rd.value(Bits.sign(h),d,nd,eb) == F.F64{h,l} : F.F64}:
  Config.ReaderConfig{normal,+grid,negative,positive,fix,table,fast,full,cube,room,word,radix,five,bp,cp} = cfg
  (first,second) = proofs
  +C = Rat.numerator(Big.value(base,d),eb,1073741824)
  +D = Rat.denominator(eb,1073741824)
  with_plan(base,cap,half,lim,bias,h,l,d,nd,eb,T0,K,cfg,common,key,tp,valid,nz,dp,width,Copy.split(d,base,can),
    Replay.prepared(cap,lim,Bits.sign(h),C,D,F.F64{h,l},dp,Target.exact(base,cap,half,lim,h,l,C,D,grid,valid,nz,dp,first)),
    Model.exact(base,cap,half,lim,h,l,grid,valid),second)

def exact(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+h: U32,+l: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+T0: Nat,+K: Nat,
    cfg: Config.ReaderConfig<base,cap,half,lim,bias>,common: {Nat.pow(10n,350n) == T0 : Nat},key: {L.pow2(2048n) == K : Nat},tp: N.lt(0n,T0),
    valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},nz: {Packed.zero(h,l) == False{} : Bool},
    width: Width.Counted<Big.value(base,d),nd,20n>,can: Canon.canonical(d,base),
    inside: Mid.rational_at(Packed.parity(l),SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824))) ->
    {F.Rd.value(Bits.sign(h),d,nd,eb) == F.F64{h,l} : F.F64}:
  inputs(base,cap,half,lim,bias,h,l,d,nd,eb,T0,K,cfg,common,key,tp,valid,nz,Power.power_pos(Offset.minus(eb,1073741824),10n,{==}),width,can,
    copies(SeedAt.actual(base,h,l,Fields.biased(h),Packed.adjust(h,l)),Packed.parity(l),Rat.numerator(Big.value(base,d),eb,1073741824),Rat.denominator(eb,1073741824),inside))
