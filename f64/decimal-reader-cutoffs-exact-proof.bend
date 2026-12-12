import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-reader-cutoff-proof.bend as Guard
import ./decimal-reader-cutoff-index-proof.bend as Index
import ./decimal-reader-cutoff-scale-proof.bend as Scale
import ./decimal-power-comparison-proof.bend as Power
import ./decimal-fix-proof.bend as Fix
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def DigitWidth(+n: Nat,+k: Nat) -> Type:
  N.le(Nat.pow(10n,k),n) & N.lt(n,Nat.pow(10n,1n+k))

def guards(+radix: Nat,+base: Nat,+xs: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+word: {L.pow2(32n) == base : Nat},
    +lower: N.le(U32.to_nat(lo),Guard.total(nd,eb)),+upper: N.le(Guard.total(nd,eb),U32.to_nat(hi)),
    pos: N.lt(0n,Big.value(radix,xs)),can: Canon.canonical(xs,radix)) -> Guard.Guards<xs,nd,eb,lo,hi>:
  +t = Guard.total(nd,eb)
  +k = U32.to_nat(hi)
  +room : N.lt(k,base) = (%word : N.lt(k,_); L.u32_to_nat_lt(hi))
  Guard.guarded(radix,xs,nd,eb,lo,hi,base,word,N.lt_of_le_of_lt(t,k,base,upper,room),pos,can,lower,upper)

def negative(+radix: Nat,+base: Nat,+xs: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+bias: U32,+k: Nat,+m: Nat,
    word: {L.pow2(32n) == base : Nat},+fix: Fix.Radix<radix,base>,+digits: {U32.to_nat(nd) == 1n+k : Nat},
    +index: {Nat.add(U32.to_nat(eb),m) == U32.to_nat(bias) : Nat},
    lower_cut: {Nat.add(U32.to_nat(lo),324n) == U32.to_nat(bias) : Nat},upper_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    width: DigitWidth(Big.value(radix,xs),k),pos: N.lt(0n,Big.value(radix,xs)),can: Canon.canonical(xs,radix),
    lower: N.le(Nat.pow(10n,m),Nat.mul(Big.value(radix,xs),L.pow2(1075n))),
    upper: N.lt(Big.value(radix,xs),Nat.mul(Nat.pow(10n,m),L.pow2(1024n)))) -> Guard.Guards<xs,nd,eb,lo,hi>:
  (left,right) = width
  +c = Big.value(radix,xs)
  +off = U32.to_nat(bias)
  +rank = U32.to_nat(eb)
  +low = U32.to_nat(lo)
  +high = U32.to_nat(hi)
  +huge = Power.hi(1024n,310n,radix,base,fix,{==})
  +tiny = Power.hi(1075n,325n,radix,base,fix,{==})
  +a = Scale.negative_low(1n+k,m,324n,c,L.pow2(1075n),right,lower,tiny,Field.pow2_pos(1075n))
  +b = Scale.negative_high(k,m,310n,c,L.pow2(1024n),left,upper,huge)
  guards(radix,base,xs,nd,eb,lo,hi,word,
    (%Equal.sym(Nat,U32.to_nat(nd),1n+k,digits) : N.le(low,Nat.add(_,rank)); Index.neg_low(1n+k,rank,m,off,low,324n,index,lower_cut,a)),
    (%Equal.sym(Nat,U32.to_nat(nd),1n+k,digits) : N.le(Nat.add(_,rank),high); Index.neg_high(1n+k,rank,m,off,high,310n,index,upper_cut,b)),pos,can)

def at_positive(+radix: Nat,+base: Nat,+xs: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+k: Nat,
    word: {L.pow2(32n) == base : Nat},+digits: {U32.to_nat(nd) == 1n+k : Nat},pos: N.lt(0n,Big.value(radix,xs)),can: Canon.canonical(xs,radix),
    bounds: N.le(U32.to_nat(lo),Nat.add(1n+k,U32.to_nat(eb))) & N.le(Nat.add(1n+k,U32.to_nat(eb)),U32.to_nat(hi))) -> Guard.Guards<xs,nd,eb,lo,hi>:
  (a,b) = bounds
  guards(radix,base,xs,nd,eb,lo,hi,word,(%Equal.sym(Nat,U32.to_nat(nd),1n+k,digits) : N.le(U32.to_nat(lo),Nat.add(_,U32.to_nat(eb))); a),
    (%Equal.sym(Nat,U32.to_nat(nd),1n+k,digits) : N.le(Nat.add(_,U32.to_nat(eb)),U32.to_nat(hi)); b),pos,can)
def positive(+radix: Nat,+base: Nat,+xs: List<&2,U32>,+nd: U32,+eb: U32,+lo: U32,+hi: U32,+bias: U32,+k: Nat,+e: Nat,
    word: {L.pow2(32n) == base : Nat},fix: Fix.Radix<radix,base>,digits: {U32.to_nat(nd) == 1n+k : Nat},
    index: {U32.to_nat(eb) == Nat.add(U32.to_nat(bias),e) : Nat},lower_cut: N.le(U32.to_nat(lo),U32.to_nat(bias)),
    upper_cut: {Nat.add(U32.to_nat(bias),310n) == U32.to_nat(hi) : Nat},
    width: DigitWidth(Big.value(radix,xs),k),pos: N.lt(0n,Big.value(radix,xs)),can: Canon.canonical(xs,radix),
    upper: N.lt(Nat.mul(Big.value(radix,xs),Nat.pow(10n,e)),L.pow2(1024n))) -> Guard.Guards<xs,nd,eb,lo,hi>:
  (left,right) = width
  +cap = Scale.positive_high(k,e,310n,Big.value(radix,xs),L.pow2(1024n),left,upper,Power.hi(1024n,310n,radix,base,fix,{==}))
  at_positive(radix,base,xs,nd,eb,lo,hi,k,word,digits,pos,can,
    Index.pos_range(1n+k,U32.to_nat(eb),e,U32.to_nat(bias),U32.to_nat(lo),U32.to_nat(hi),310n,index,lower_cut,upper_cut,cap))

