import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-div-proof.bend as Copy
import ./decimal-fix-proof.bend as Fix
import ./decimal-reader-scanner-ratio-proof.bend as Sc
import ./decimal-reader-scanner-width-proof.bend as Digits
import ./decimal-reader-cutoffs-exact-proof.bend as Cut
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-cutoff-scale-proof.bend as Scale
import ./decimal-reader-positive-native-proof.bend as Native
import ./decimal-reader-positive-slow-proof.bend as Positive
import ./decimal-reader-fraction-proof.bend as Raw
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def outcome(+s: U32,+xs: List<&2,U32>,+nd: U32,+eb: U32,+low: U32,+high: U32,+e: U32,+goal: F.F64) -> Type:
  Guard.Guards<xs,nd,eb,low,high> & {F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,xs),e) == goal : F.F64}

def exponent_bound(+n: Nat,+k: Nat,+c: Nat,+huge: Nat,
    lo: N.le(Nat.pow(10n,k),c),upper: N.lt(Nat.mul(c,Nat.pow(10n,n)),huge),extent: N.le(huge,Nat.pow(10n,310n))) -> N.le(n,310n):
  +span = Scale.positive_high(k,n,310n,c,huge,lo,upper,extent)
  N.le_trans(n,Nat.add(1n+k,n),310n,N.le_add_left(n,1n+k),span)

def bounded(+base: Nat,+radix: Nat,+s: U32,+xs: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,+k: Nat,
    +low: U32,+high: U32,+bias: U32,+e: U32,
    lower_cut: N.le(U32.to_nat(low),U32.to_nat(bias)),upper_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(high) : Nat},
    +native: Native.Radix<base,radix>,+fix: Fix.Radix<radix,base>,+complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    +five: N.le(5n,radix),+space: N.lt(6569n,base),
    extent: N.le(L.pow2(1024n),Nat.pow(10n,310n)),
    +index: {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(e)) : Nat},
    +rank: {U32.to_nat(nd) == 1n+k : Nat},+lo: N.le(Nat.pow(10n,k),Big.value(radix,xs)),+hi: N.lt(Big.value(radix,xs),Nat.pow(10n,1n+k)),
    +pos: N.lt(0n,Big.value(radix,xs)),
    canon: Canon.canonical(xs,radix) & Canon.canonical(xs,radix) & Big.limbs(xs,radix),
    +upper: N.lt(Nat.mul(Big.value(radix,xs),Nat.pow(10n,U32.to_nat(e))),L.pow2(1024n)),
    round: Raw.Replay(base,s,Nat.mul(Big.value(radix,xs),Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) -> outcome(s,xs,nd,eb,low,high,e,goal):
  Native.Words{+word,radix_bits,+radix_rank,square,rp,wide} = native
  (ca,cb,limbs) = canon
  +n = U32.to_nat(e)
  +c = Big.value(radix,xs)
  +span = exponent_bound(n,k,c,L.pow2(1024n),lo,upper,extent)
  (Cut.positive(radix,base,xs,nd,eb,low,high,bias,k,n,word,fix,rank,index,lower_cut,upper_cut,(lo,hi),pos,ca,upper),
   Positive.scaled_entry(base,radix,s,e,xs,goal,native,complete,radix_rank,five,span,space,upper,cb,limbs,round))

def upper_at(+C: Nat,+D: Nat,+p: Nat,+ceiling: Nat,n: {C == p : Nat},d: {D == 1n : Nat},bound: N.lt(C,Nat.mul(D,ceiling))) ->
    N.lt(p,ceiling):
  %n : N.lt(_,ceiling)
  %N.one_mul(ceiling) : N.lt(C,_)
  %d : N.lt(C,Nat.mul(_,ceiling))
  bound

def replay_at(+base: Nat,+s: U32,+C: Nat,+D: Nat,+p: Nat,+bias: Nat,+goal: F.F64,
    n: {C == p : Nat},d: {D == 1n : Nat},proof: Raw.Replay(base,s,C,D,bias,goal)) -> Raw.Replay(base,s,p,1n,bias,goal):
  %n : Raw.Replay(base,s,_,1n,bias,goal)
  %d : Raw.Replay(base,s,C,_,bias,goal)
  proof

def matched(+base: Nat,+radix: Nat,+s: U32,+xs: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    +low: U32,+high: U32,+bias: U32,
    lower_cut: N.le(U32.to_nat(low),U32.to_nat(bias)),upper_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(high) : Nat},
    native: Native.Radix<base,radix>,fix: Fix.Radix<radix,base>,complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    five: N.le(5n,radix),space: N.lt(6569n,base),
    extent: N.le(L.pow2(1024n),Nat.pow(10n,310n)),
    ratio: {Sc.numerator(Big.value(radix,xs),eb,bias) == Nat.mul(Big.value(radix,xs),Nat.pow(10n,U32.to_nat(U32.sub(eb,bias)))) : Nat} &
      {Sc.denominator(eb,bias) == 1n : Nat} &
      {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),U32.to_nat(U32.sub(eb,bias))) : Nat},
    digits: Digits.Digits<Big.value(radix,xs),nd>,pos: N.lt(0n,Big.value(radix,xs)),can: Canon.canonical(xs,radix),
    upper: N.lt(Sc.numerator(Big.value(radix,xs),eb,bias),Nat.mul(Sc.denominator(eb,bias),L.pow2(1024n))),
    round: Raw.Replay(base,s,Sc.numerator(Big.value(radix,xs),eb,bias),Sc.denominator(eb,bias),5235n,goal)) -> outcome(s,xs,nd,eb,low,high,U32.sub(eb,bias),goal):
  (+ne,+de,index) = ratio
  Digits.Band{k,rank,unused,lo,hi} = digits
  +c = Big.value(radix,xs)
  +C = Sc.numerator(c,eb,bias)
  +D = Sc.denominator(eb,bias)
  +p = Nat.mul(c,Nat.pow(10n,U32.to_nat(U32.sub(eb,bias))))
  bounded(base,radix,s,xs,nd,eb,goal,k,low,high,bias,U32.sub(eb,bias),lower_cut,upper_cut,native,fix,complete,five,space,extent,index,rank,lo,hi,pos,Copy.split(xs,radix,can),
    upper_at(C,D,p,L.pow2(1024n),ne,de,upper),
    replay_at(base,s,C,D,p,5235n,goal,ne,de,round))
