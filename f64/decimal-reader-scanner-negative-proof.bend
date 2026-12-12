import Base
import ./f64.bend as F
import ./decimal-reader-negative-slow-proof.bend as Neg
import ./decimal-reader-window-proof.bend as Window
import ./decimal-reader-cutoffs-exact-proof.bend as Cut
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-cutoff-scale-proof.bend as Scale
import ./decimal-reader-scanner-ratio-proof.bend as Sc
import ./decimal-reader-scanner-width-proof.bend as Digits
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-positive-cut-proof.bend as Pow
import ./decimal-div-proof.bend as Copy
import ./decimal-fix-proof.bend as Fix
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-bits-proof.bend as Bits
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def outcome(+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+m: U32,+goal: F.F64) -> Type:
  Guard.Guards<d,nd,eb,lo,hi> & {F.Rd.neg(s,d,m) == goal : F.F64}

def exponent_bound(+m: Nat,+k: Nat,+c: Nat,+power: Nat,cap: N.le(1n+k,20n),lo: N.lt(c,Nat.pow(10n,1n+k)),
    lower: N.le(Nat.pow(10n,m),Nat.mul(c,power)),tiny: N.le(power,Nat.pow(10n,325n)),pos: N.lt(0n,power)) -> N.le(m,344n):
  N.le_trans(m,Nat.add(1n+k,324n),344n,Scale.negative_low(1n+k,m,324n,c,power,lo,lower,tiny,pos),
    N.add_le_add_right(1n+k,20n,324n,cap))

def bounded(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+m: U32,+goal: F.F64,+k: Nat,
    +lo: U32,+hi: U32,+bias: U32,+b: Nat,+blocks: Nat,
    lo_cut: {Nat.add(U32.to_nat(lo),324n) == U32.to_nat(bias) : Nat},hi_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    cfg: Window.Radix<base,cap,half>,fix: Fix.Radix<base,cap>,word: {L.pow2(32n) == cap : Nat},five: N.le(5n,base),
    power: {Nat.pow(base,blocks) == L.pow2(b) : Nat},width: N.lt(Bits.total(blocks),cap),space: N.lt(Nat.add(5169n,b),cap),
    guard: N.lt(Nat.add(b,66n),cap),max: N.le(Nat.add(b,344n),5169n),den_span: N.lt(Nat.mul(344n,4n),b),coef_span: N.le(Nat.pow(10n,20n),L.pow2(b)),
    log_tiny: N.le(L.pow2(1075n),Nat.pow(10n,325n)),
    index: {Nat.add(U32.to_nat(eb),U32.to_nat(m)) == U32.to_nat(bias) : Nat},
    rank: {U32.to_nat(nd) == 1n+k : Nat},+digits: N.le(1n+k,20n),first: N.le(Nat.pow(10n,k),Big.value(base,d)),+last: N.lt(Big.value(base,d),Nat.pow(10n,1n+k)),
    +pos: N.lt(0n,Big.value(base,d)),can: Canon.canonical(d,base) & Canon.canonical(d,base) & Big.limbs(d,base),
    +lower: N.le(Nat.pow(10n,U32.to_nat(m)),Nat.mul(Big.value(base,d),L.pow2(1075n))),
    upper: N.lt(Big.value(base,d),Nat.mul(Nat.pow(10n,U32.to_nat(m)),L.pow2(1024n))),
    round: Raw.Replay(cap,s,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) -> outcome(s,d,nd,eb,lo,hi,m,goal):
  (a,v,unused) = can
  +c = Big.value(base,d)
  +n = U32.to_nat(m)
  +extent = exponent_bound(n,k,c,L.pow2(1075n),digits,last,lower,log_tiny,Field.pow2_pos(1075n))
  +end = N.le_trans(Nat.pow(10n,1n+k),Nat.pow(10n,20n),L.pow2(b),Pow.power_mono(1n+k,20n,10n,{==},digits),coef_span)
  (Cut.negative(base,cap,d,nd,eb,lo,hi,bias,k,n,word,fix,rank,index,lo_cut,hi_cut,(first,last),pos,a,lower,upper),
   Neg.exact(base,cap,half,s,m,d,goal,b,344n,blocks,cfg,power,width,space,guard,max,extent,pos,
     N.lt_of_lt_of_le(c,Nat.pow(10n,1n+k),L.pow2(b),last,end),den_span,five,v,round))

def lower_at(+C: Nat,+D: Nat,+c: Nat,+d: Nat,+z: Nat,ce: {C == c : Nat},de: {D == d : Nat},lower: N.le(D,Nat.mul(C,z))) ->
    N.le(d,Nat.mul(c,z)):
  %ce : N.le(d,Nat.mul(_,z))
  %de : N.le(_,Nat.mul(C,z))
  lower

def upper_at(+C: Nat,+D: Nat,+c: Nat,+d: Nat,+z: Nat,ce: {C == c : Nat},de: {D == d : Nat},upper: N.lt(C,Nat.mul(D,z))) ->
    N.lt(c,Nat.mul(d,z)):
  %ce : N.lt(_,Nat.mul(d,z))
  %de : N.lt(C,Nat.mul(_,z))
  upper

def replay_at(+cap: Nat,+s: U32,+C: Nat,+D: Nat,+c: Nat,+d: Nat,+bias: Nat,+goal: F.F64,ce: {C == c : Nat},de: {D == d : Nat},
    round: Raw.Replay(cap,s,C,D,bias,goal)) -> Raw.Replay(cap,s,c,d,bias,goal):
  %ce : Raw.Replay(cap,s,_,d,bias,goal)
  %de : Raw.Replay(cap,s,C,_,bias,goal)
  round

def matched(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,+lo: U32,+hi: U32,+bias: U32,+b: Nat,+blocks: Nat,
    lo_cut: {Nat.add(U32.to_nat(lo),324n) == U32.to_nat(bias) : Nat},hi_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    cfg: Window.Radix<base,cap,half>,fix: Fix.Radix<base,cap>,word: {L.pow2(32n) == cap : Nat},five: N.le(5n,base),
    power: {Nat.pow(base,blocks) == L.pow2(b) : Nat},width: N.lt(Bits.total(blocks),cap),space: N.lt(Nat.add(5169n,b),cap),
    guard: N.lt(Nat.add(b,66n),cap),max: N.le(Nat.add(b,344n),5169n),den_span: N.lt(Nat.mul(344n,4n),b),coef_span: N.le(Nat.pow(10n,20n),L.pow2(b)),
    log_tiny: N.le(L.pow2(1075n),Nat.pow(10n,325n)),
    ratio: {Sc.numerator(Big.value(base,d),eb,bias) == Big.value(base,d) : Nat} &
      {Sc.denominator(eb,bias) == Nat.pow(10n,U32.to_nat(U32.sub(bias,eb))) : Nat} &
      {Nat.add(U32.to_nat(eb),U32.to_nat(U32.sub(bias,eb))) == U32.to_nat(bias) : Nat},
    digits: Digits.Digits<Big.value(base,d),nd>,pos: N.lt(0n,Big.value(base,d)),can: Canon.canonical(d,base),
    lower: N.le(Sc.denominator(eb,bias),Nat.mul(Sc.numerator(Big.value(base,d),eb,bias),L.pow2(1075n))),
    upper: N.lt(Sc.numerator(Big.value(base,d),eb,bias),Nat.mul(Sc.denominator(eb,bias),L.pow2(1024n))),
    round: Raw.Replay(cap,s,Sc.numerator(Big.value(base,d),eb,bias),Sc.denominator(eb,bias),5235n,goal)) ->
    outcome(s,d,nd,eb,lo,hi,U32.sub(bias,eb),goal):
  (+ce,+de,index) = ratio
  Digits.Band{k,rank,limit,first,last} = digits
  +m = U32.sub(bias,eb)
  +c = Big.value(base,d)
  +v = Nat.pow(10n,U32.to_nat(m))
  +C = Sc.numerator(c,eb,bias)
  +D = Sc.denominator(eb,bias)
  bounded(base,cap,half,s,d,nd,eb,m,goal,k,lo,hi,bias,b,blocks,lo_cut,hi_cut,cfg,fix,word,five,power,width,space,guard,max,den_span,coef_span,log_tiny,
    index,rank,limit,first,last,pos,Copy.split(d,base,can),lower_at(C,D,c,v,L.pow2(1075n),ce,de,lower),
    upper_at(C,D,c,v,L.pow2(1024n),ce,de,upper),replay_at(cap,s,C,D,c,v,5235n,goal,ce,de,round))
