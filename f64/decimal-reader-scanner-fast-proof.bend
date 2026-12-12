import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-reader-config-proof.bend as Config
import ./decimal-reader-value-join-proof.bend as Join
import ./decimal-reader-fast-range-proof.bend as Range
import ./decimal-reader-fast-index-proof.bend as Index
import ./decimal-reader-fast-coefficient-proof.bend as Coefficient
import ./decimal-reader-cache-native-proof.bend as Cache
import ./decimal-reader-cache-scale-proof.bend as Scale
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-cache-table-proof.bend as Table
import ./decimal-reader-scanner-ratio-proof.bend as Sc
import ./decimal-reader-positive-native-proof.bend as Positive
import ./decimal-reader-scanner-width-proof.bend as Digits
import ./decimal-reader-cache-replay-proof.bend as Replay
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-normalize-proof.bend as Norm
import ./decimal-reader-left-wide-proof.bend as Wide
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def decimal(+c: Nat,+lo: U32,+eb: U32,+bias: U32,+t: Nat,+T0: Nat,common: {Nat.pow(10n,t) == T0 : Nat},
    shift: {Nat.add(U32.to_nat(U32.sub(eb,lo)),Offset.minus(eb,bias)) == Nat.add(Offset.plus(eb,bias),t) : Nat}) ->
    {Nat.mul(Nat.mul(c,Nat.pow(10n,U32.to_nat(U32.sub(eb,lo)))),Sc.denominator(eb,bias)) == Nat.mul(Sc.numerator(c,eb,bias),T0) : Nat}:
  %common : {Nat.mul(Nat.mul(c,Nat.pow(10n,U32.to_nat(U32.sub(eb,lo)))),Sc.denominator(eb,bias)) == Nat.mul(Sc.numerator(c,eb,bias),_) : Nat}
  Scale.decimal(c,U32.to_nat(U32.sub(eb,lo)),Offset.minus(eb,bias),Offset.plus(eb,bias),t,shift)

def supported(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+s: U32,+d: List<&2,U32>,+eb: U32,+goal: F.F64,
    +r: Nat,+m: Nat,+S: Nat,+mm: Nat,+mp: Nat,+T0: Nat,+K: Nat,+even: Bool,
    +cfg: Config.ReaderConfig<base,cap,half,lim,bias>,+common: {Nat.pow(10n,350n) == T0 : Nat},+key: {L.pow2(2048n) == K : Nat},+tp: N.lt(0n,T0),
    +lo: N.le(U32.to_nat(1073741474),U32.to_nat(eb)),hi: N.le(U32.to_nat(eb),U32.to_nat(1073742174)),
    center_word: {Nat.add(U32.to_nat(1073741474),350n) == U32.to_nat(1073741824) : Nat},span: {Nat.add(U32.to_nat(1073741474),700n) == U32.to_nat(1073742174) : Nat},
    cx: N.lt(0n,Big.value(base,d)),+fit: N.lt(Big.value(base,d),Nat.mul(cap,cap)),limbs: Big.limbs(d,base),
    dp: N.lt(0n,Sc.denominator(eb,1073741824)),mp_pos: N.lt(0n,mp),center: {r == Nat.mul(Nat.double(m),mp) : Nat},width: N.lt(m,L.pow2(53n)),
    inside: Mid.rational(even,r,S,mm,mp,Sc.numerator(Big.value(base,d),eb,1073741824),Sc.denominator(eb,1073741824)),nz: {F.F64.is_zero(goal) == False{} : Bool},
    plan: Replay.Both(cap,lim,s,goal,even,r,S,mm,mp)) ->
    Accept.Accepted<F.Fast.read.power(s,d,P.get(U32.sub(eb,1073741474))),goal>:
  Config.ReaderConfig{normal,grid,negative,positive,fix,table,fast,full,cube,room,+word,radix,five,bp,cp} = cfg
  Positive.Words{pword,radix_bits,radix_rank,square,rp,wide} = positive
  +idx = U32.sub(eb,1073741474)
  +i = U32.to_nat(idx)
  +p = P.get(idx)
  +limfit = Index.index(eb,1073741474,1073742174,700n,lo,hi,span)
  +c = Big.value(base,d)
  +C = Sc.numerator(c,eb,1073741824)
  +D = Sc.denominator(eb,1073741824)
  +x = F.Fast.low(F.Big.w4(d))
  +rank = Coefficient.exact(cap,base,d,N.succ_le_of_lt(0n,cap,cp),rp,word,radix_bits,square,limbs,fit)
  Join.power(s,d,p,goal,Cache.at(base,cap,half,lim,bias,s,goal,x,p,i,c,C,D,r,m,S,mm,mp,even,T0,K,cfg,tp,key,limfit,cx,rank,
    Table.verified(base,cap,T0,K,idx,table,common,key,tp,limfit),dp,mp_pos,center,width,inside,nz,
    decimal(c,1073741474,eb,1073741824,350n,T0,common,Index.exponent(eb,1073741474,1073741824,350n,lo,center_word,Offset.exact(eb,1073741824))),plan))

def through(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+bias: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    +r: Nat,+m: Nat,+S: Nat,+mm: Nat,+mp: Nat,+T0: Nat,+K: Nat,+even: Bool,
    +cfg: Config.ReaderConfig<base,cap,half,lim,bias>,common: {Nat.pow(10n,350n) == T0 : Nat},key: {L.pow2(2048n) == K : Nat},tp: N.lt(0n,T0),
    flags: {U32.is_le(nd,19) == True{} : Bool} & {U32.is_ge(eb,1073741474) == True{} : Bool} & {U32.is_le(eb,1073742174) == True{} : Bool},
    digits: Digits.Digits<Big.value(base,d),nd>,cx: N.lt(0n,Big.value(base,d)),limbs: Big.limbs(d,base),
    dp: N.lt(0n,Sc.denominator(eb,1073741824)),mp_pos: N.lt(0n,mp),center: {r == Nat.mul(Nat.double(m),mp) : Nat},width: N.lt(m,L.pow2(53n)),
    inside: Mid.rational(even,r,S,mm,mp,Sc.numerator(Big.value(base,d),eb,1073741824),Sc.denominator(eb,1073741824)),nz: {F.F64.is_zero(goal) == False{} : Bool},
    plan: Replay.Both(cap,lim,s,goal,even,r,S,mm,mp)) ->
    Accept.Accepted<F.Fast.read.power(s,d,P.get(U32.sub(eb,1073741474))),goal>:
  Config.ReaderConfig{normal,grid,negative,positive,fix,table,fast,full,cube,room,word,radix,five,bp,cp} = cfg
  (num,lo,hi) = flags
  Digits.Band{+k,+rank,unused,lower,upper} = digits
  +center_eq = Index.span(1073741474,1073741824,350n,Config.word_le(1073741474,1073741824,{==}),{==})
  +span = Index.span(1073741474,1073742174,700n,Config.word_le(1073741474,1073742174,{==}),{==})
  +coef = Big.value(base,d)
  +bound = Norm.power_at(64n,Wide.square(cap),Nat.mul(cap,cap),full,{==})
  +fit = Range.coefficient(coef,1n+k,Nat.mul(cap,cap),(%rank : N.le(_,19n); Config.word_le(nd,19,num)),upper,bound)
  supported(base,cap,half,lim,bias,s,d,eb,goal,r,m,S,mm,mp,T0,K,even,cfg,common,key,tp,
    Range.ge(eb,1073741474,lo),Config.word_le(eb,1073742174,hi),center_eq,span,cx,fit,limbs,dp,mp_pos,center,width,inside,nz,plan)
