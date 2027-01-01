import Base
import ./f64.bend as F
import ./decimal-reader-bit-bound-proof.bend as Bound
import ./decimal-reader-window-proof.bend as Window
import ./decimal-reader-negative-aligned-proof.bend as Aligned
import ./decimal-reader-negative-entry-proof.bend as Entry
import ./decimal-reader-negative-scale-proof.bend as Exp
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-denominator-proof.bend as Den
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-bits-proof.bend as Bits
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-div-proof.bend as Copy
import ./decimal-positive-cut-proof.bend as Power
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Sized<-base: Nat,-d: List<&2,U32>,-k: Nat> is Type:
  Measured{g: Nat,bits: {U32.to_nat(F.Big.bits(d)) == 1n+g : Nat},bound: N.le(U32.to_nat(F.Big.bits(d)),k),
    interval: Window.Interval<base,d,g>,limbs: Big.limbs(d,base)}

def measured(+base: Nat,+d: List<&2,U32>,+k: Nat,bits: Bits.Bits<base,d>,mag: N.lt(Big.value(base,d),L.pow2(k)),
    can: Canon.canonical(d,base),limbs: Big.limbs(d,base)) -> Sized<base,d,k>:
  Bits.Bits{+g,+width,+lo,hi} = bits
  Measured{g,width,Bound.limit(base,d,k,g,width,lo,mag),Window.Interval{lo,hi,can},limbs}

def from_copy(+base: Nat,+cap: Nat,+d: List<&2,U32>,+k: Nat,
    word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},pos: N.lt(0n,Big.value(base,d)),room: N.lt(Bits.total(List.length(&2,U32,d)),cap),
    mag: N.lt(Big.value(base,d),L.pow2(k)),c: Canon.canonical(d,base) & Canon.canonical(d,base) & Big.limbs(d,base)) -> Sized<base,d,k>:
  (a,b,limbs) = c
  measured(base,d,k,Bound.measure(d,base,cap,word,radix,pos,room,a),mag,b,limbs)

def with_width(+base: Nat,+cap: Nat,+d: List<&2,U32>,+k: Nat,
    word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},pos: N.lt(0n,Big.value(base,d)),room: N.lt(Bits.total(List.length(&2,U32,d)),cap),
    mag: N.lt(Big.value(base,d),L.pow2(k)),can: Canon.canonical(d,base)) -> Sized<base,d,k>:
  from_copy(base,cap,d,k,word,radix,pos,room,mag,Copy.split(d,base,can))

def with_canon(+base: Nat,+cap: Nat,+d: List<&2,U32>,+k: Nat,+blocks: Nat,
    word: {L.pow2(32n) == cap : Nat},radix: {L.pow2(16n) == base : Nat},block: {Nat.pow(base,blocks) == L.pow2(k) : Nat},
    rp: N.lt(0n,base),pos: N.lt(0n,Big.value(base,d)),max: N.lt(Bits.total(blocks),cap),
    +mag: N.lt(Big.value(base,d),L.pow2(k)),c: Canon.canonical(d,base) & Canon.canonical(d,base) & Big.limbs(d,base)) -> Sized<base,d,k>:
  (a,b,limbs) = c
  +room = Bound.length_room(d,base,cap,blocks,rp,a,(%Equal.sym(Nat,Nat.pow(base,blocks),L.pow2(k),block) : N.lt(Big.value(base,d),_); mag),max)
  with_width(base,cap,d,k,word,radix,pos,room,mag,b)

def route(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+m: U32,+d: List<&2,U32>,+v: List<&2,U32>,+goal: F.F64,+n: Nat,+g: Nat,
    +window: Window.Radix<base,cap,half>,word: {L.pow2(32n) == cap : Nat},
    +ed: {U32.to_nat(F.Big.bits(d)) == 1n+n : Nat},+es: {U32.to_nat(F.Big.bits(v)) == 1n+g : Nat},
    +room: N.lt(Nat.add(1n+g,66n),cap),
    sum: {Nat.add(Nat.add(U32.to_nat(Exp.exponent(F.Big.bits(d),F.Big.bits(v),m)),U32.to_nat(m)),U32.to_nat(F.Big.bits(v))) == Nat.add(5169n,U32.to_nat(F.Big.bits(d))) : Nat},
    aligned: Align.Route<F.Big.bits(d),F.Big.bits(v),n,g>,a: Window.Interval<base,d,n>,b: Window.Interval<base,v,g>,
    dl: Big.limbs(d,base),vl: Big.limbs(v,base),de: {Big.value(base,v) == Nat.pow(5n,U32.to_nat(m)) : Nat},
    round: Raw.Replay(cap,s,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) -> {F.Rd.neg.s(s,d,v,m) == goal : F.F64}:
  Align.Route{left,guard,gap} = aligned
  +bd = F.Big.bits(d)
  +bs = F.Big.bits(v)
  Entry.with_bits(s,d,v,m,goal,Aligned.at(left,base,cap,half,s,d,v,m,goal,n,g,window,bd,bs,guard,ed,es,gap,sum,a,b,dl,vl,de,round))

def prepared(+base: Nat,+cap: Nat,+half: Nat,+s: U32,+m: U32,+d: List<&2,U32>,+v: List<&2,U32>,+goal: F.F64,+k: Nat,+u: Nat,
    window: Window.Radix<base,cap,half>,+word: {L.pow2(32n) == cap : Nat},+space: N.lt(Nat.add(5169n,k),cap),
    guard: N.lt(Nat.add(k,66n),cap),maximum: N.le(Nat.add(k,u),5169n),le: N.le(U32.to_nat(m),u),
    a: Sized<base,d,k>,b: Sized<base,v,k>,de: {Big.value(base,v) == Nat.pow(5n,U32.to_nat(m)) : Nat},
    round: Raw.Replay(cap,s,Big.value(base,d),Nat.pow(10n,U32.to_nat(m)),5235n,goal)) -> {F.Rd.neg.s(s,d,v,m) == goal : F.F64}:
  Measured{+n,+ed,bd,a0,dl} = a
  Measured{+g,+es,+bs,b0,vl} = b
  +nd = U32.to_nat(F.Big.bits(d))
  +ns = U32.to_nat(F.Big.bits(v))
  +m0 = U32.to_nat(m)
  +target = Nat.add(5169n,nd)
  +room : N.lt(Nat.add(1n+g,66n),cap) =
    (%es : N.lt(Nat.add(_,66n),cap); N.lt_of_le_of_lt(Nat.add(ns,66n),Nat.add(k,66n),cap,N.add_le_add_right(ns,k,66n,bs),guard))
  +safe = N.lt_of_le_of_lt(target,Nat.add(5169n,k),cap,N.add_le_add_left(nd,k,5169n,bd),space)
  +fit = N.le_trans(Nat.add(ns,m0),Nat.add(k,u),target,N.add_le_add(ns,m0,k,u,bs,le),
     N.le_trans(Nat.add(k,u),5169n,target,maximum,N.le_add_right(5169n,nd)))
  route(base,cap,half,s,m,d,v,goal,n,g,window,word,ed,es,room,Exp.native_total(F.Big.bits(d),F.Big.bits(v),m,cap,word,safe,fit),
    Align.route(F.Big.bits(d),F.Big.bits(v),n,g,cap,word,ed,es,room),a0,b0,dl,vl,de,round)
