import Base
import ./f64.bend as F
import ./decimal-reader-dispatch-proof.bend as Dispatch
import ./decimal-reader-scanner-positive-proof.bend as Pos
import ./decimal-reader-scanner-negative-proof.bend as Neg
import ./decimal-reader-scanner-width-proof.bend as Digits
import ./decimal-reader-scanner-ratio-proof.bend as Sc
import ./decimal-reader-config-proof.bend as Config
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-bits-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def selected(flag: Bool,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    test: {U32.is_ge(eb,1073741824) == flag : Bool},guard: Guard.Guards<d,nd,eb,1073741500,1073742134>,
    proof: {F.Rd.value.slow.exp(flag,s,d,eb) == goal : F.F64}) -> {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  Dispatch.selected(s,d,nd,eb,goal,guard,
    (%Equal.sym(Bool,U32.is_ge(eb,1073741824),flag,test) : {F.Rd.value.slow.exp(_,s,d,eb) == goal : F.F64}; proof))

def choose(flag: Bool,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    test: {U32.is_ge(eb,1073741824) == flag : Bool},
    proof: Guard.Guards<d,nd,eb,1073741500,1073742134> & {F.Rd.value.slow.exp(flag,s,d,eb) == goal : F.F64}) ->
    {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  (guard,rounded) = proof
  selected(flag,s,d,nd,eb,goal,test,guard,rounded)

def positive_size(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+b: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,+lo: U32,+hi: U32,+bias: U32,
    cfg: Config.ReaderConfig<base,cap,half,lim,b>,test: {U32.is_ge(eb,bias) == True{} : Bool},
    low_cut: N.le(U32.to_nat(lo),U32.to_nat(bias)),hi_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    hi_binary: N.le(L.pow2(1024n),Nat.pow(10n,310n)),
    digits: Digits.Digits<Big.value(base,d),nd>,pos: N.lt(0n,Big.value(base,d)),can: Canon.canonical(d,base),
    upper: N.lt(Sc.numerator(Big.value(base,d),eb,bias),Nat.mul(Sc.denominator(eb,bias),L.pow2(1024n))),
    round: Raw.Replay(cap,s,Sc.numerator(Big.value(base,d),eb,bias),Sc.denominator(eb,bias),5235n,goal)) ->
    Pos.outcome(s,d,nd,eb,lo,hi,U32.sub(eb,bias),goal):
  Config.ReaderConfig{normal,grid,negative,positive,fix,table,fast,full,cube,space,word,radix,five,bp,cp} = cfg
  Pos.matched(cap,base,s,d,nd,eb,goal,lo,hi,bias,low_cut,hi_cut,
    positive,fix,Config.blocks(base,64n,1024n,radix,{==}),five,space,hi_binary,Sc.positive(Big.value(base,d),eb,bias,test),digits,pos,can,upper,round)

def negative_size(+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+b: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,+lo: U32,+hi: U32,+bias: U32,
    cfg: Config.ReaderConfig<base,cap,half,lim,b>,test: {U32.is_ge(eb,bias) == False{} : Bool},
    lo_cut: {Nat.add(U32.to_nat(lo),324n) == U32.to_nat(bias) : Nat},hi_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    coef_span: N.le(Nat.pow(10n,20n),L.pow2(1392n)),log_tiny: N.le(L.pow2(1075n),Nat.pow(10n,325n)),
    digits: Digits.Digits<Big.value(base,d),nd>,pos: N.lt(0n,Big.value(base,d)),can: Canon.canonical(d,base),
    lower: N.le(Sc.denominator(eb,bias),Nat.mul(Sc.numerator(Big.value(base,d),eb,bias),L.pow2(1075n))),
    upper: N.lt(Sc.numerator(Big.value(base,d),eb,bias),Nat.mul(Sc.denominator(eb,bias),L.pow2(1024n))),
    round: Raw.Replay(cap,s,Sc.numerator(Big.value(base,d),eb,bias),Sc.denominator(eb,bias),5235n,goal)) ->
    Neg.outcome(s,d,nd,eb,lo,hi,U32.sub(bias,eb),goal):
  Config.ReaderConfig{normal,grid,negative,positive,fix,table,fast,full,cube,+space,word,radix,five,bp,cp} = cfg
  Neg.matched(base,cap,half,s,d,nd,eb,goal,lo,hi,bias,1392n,87n,
    lo_cut,hi_cut,negative,fix,word,five,Config.blocks(base,87n,1392n,radix,{==}),
    N.lt_of_le_of_lt(Bits.total(87n),6569n,cap,Config.nat_le_at(1408,6569,Bits.total(87n),6569n,{==},{==},{==}),space),
    N.lt_of_le_of_lt(Nat.add(5169n,1392n),6569n,cap,Config.nat_le_at(6561,6569,Nat.add(5169n,1392n),6569n,{==},{==},{==}),space),
    N.lt_of_le_of_lt(Nat.add(1392n,66n),6569n,cap,Config.nat_le_at(1458,6569,Nat.add(1392n,66n),6569n,{==},{==},{==}),space),
    Config.nat_le_at(1736,5169,Nat.add(1392n,344n),5169n,{==},{==},{==}),Config.nat_lt_at(1376,1392,Nat.mul(344n,4n),1392n,{==},{==},{==}),coef_span,log_tiny,
    Sc.negative(Big.value(base,d),eb,bias,test),digits,pos,can,lower,upper,round)

def branch(flag: Bool,+base: Nat,+cap: Nat,+half: Nat,+lim: Nat,+b: Nat,+s: U32,+d: List<&2,U32>,+nd: U32,+eb: U32,+goal: F.F64,
    cfg: Config.ReaderConfig<base,cap,half,lim,b>,+test: {U32.is_ge(eb,1073741824) == flag : Bool},
    lo_le: N.le(U32.to_nat(1073741500),U32.to_nat(1073741824)),
    lo_cut: {Nat.add(U32.to_nat(1073741500),324n) == U32.to_nat(1073741824) : Nat},hi_cut: {Nat.add(U32.to_nat(1073741824),310n) == U32.to_nat(1073742134) : Nat},
    coef_span: N.le(Nat.pow(10n,20n),L.pow2(1392n)),log_tiny: N.le(L.pow2(1075n),Nat.pow(10n,325n)),log_huge: N.le(L.pow2(1024n),Nat.pow(10n,310n)),
    digits: Digits.Digits<Big.value(base,d),nd>,pos: N.lt(0n,Big.value(base,d)),can: Canon.canonical(d,base),
    lower: N.le(Sc.denominator(eb,1073741824),Nat.mul(Sc.numerator(Big.value(base,d),eb,1073741824),L.pow2(1075n))),
    upper: N.lt(Sc.numerator(Big.value(base,d),eb,1073741824),Nat.mul(Sc.denominator(eb,1073741824),L.pow2(1024n))),
    round: Raw.Replay(cap,s,Sc.numerator(Big.value(base,d),eb,1073741824),Sc.denominator(eb,1073741824),5235n,goal)) ->
    {F.Rd.value.pick(None{},s,d,nd,eb) == goal : F.F64}:
  match flag:
    case True{}:
      choose(True{},s,d,nd,eb,goal,test,positive_size(base,cap,half,lim,b,s,d,nd,eb,goal,1073741500,1073742134,1073741824,cfg,test,lo_le,hi_cut,log_huge,digits,pos,can,upper,round))
    case False{}:
      choose(False{},s,d,nd,eb,goal,test,negative_size(base,cap,half,lim,b,s,d,nd,eb,goal,1073741500,1073742134,1073741824,cfg,test,lo_cut,hi_cut,coef_span,log_tiny,digits,pos,can,lower,upper,round))
