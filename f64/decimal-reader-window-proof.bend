import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-sub-proof.bend as Sub
import ./decimal-div-proof.bend as Digit
import ./decimal-bits-proof.bend as Bits
import ./decimal-scale-proof.bend as Scale
import ./decimal-reader-ratio-proof.bend as Ratio
import ./decimal-alignment-proof.bend as Align
import ./decimal-reader-align-proof.bend as Shift
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Interval<-base: Nat,-xs: List<&2,U32>,-g: Nat> is Type:
  Interval{lo: N.le(L.pow2(g),Big.value(base,xs)),hi: N.lt(Big.value(base,xs),L.pow2(1n+g)),canonical: Canon.canonical(xs,base)}

type Radix<-base: Nat,-wb: Nat,-half: Nat> is Data:
  Radix{limbs: Sub.Radix<base,wb>,product: {wb == Nat.mul(base,base) : Nat},half_word: {L.pow2(31n) == half : Nat}}

def interval_from_pair(+base: Nat,+xs: List<&2,U32>,+g: Nat,c: Canon.canonical(xs,base),
    h: N.le(L.pow2(g),Big.value(base,xs)) & N.lt(Big.value(base,xs),L.pow2(1n+g))) -> Interval<base,xs,g>:
  (lo,hi) = h
  Interval{lo,hi,c}

def shifted_proof(+base: Nat,+wb: Nat,+half: Nat,+x: List<&2,U32>,+g: Nat,+k: U32,+delta: Nat,
    exact: {U32.to_nat(k) == delta : Nat},radix: Radix<base,wb,half>,lo: N.le(L.pow2(g),Big.value(base,x)),
    hi: N.lt(Big.value(base,x),L.pow2(1n+g)),canon: Canon.canonical(x,base),limbs: Big.limbs(x,base)) ->
    Interval<base,F.Big.shl(x,k),Nat.add(g,delta)>:
  Radix{cfg,+square,half_word} = radix
  Sub.Radix{+base_word,concrete,+word,room,+pos} = cfg
  interval_from_pair(base,F.Big.shl(x,k),Nat.add(g,delta),Scale.shl(x,k,base,wb,base_word,word,square,pos,canon),
    Align.scaled_interval(Big.value(base,x),Big.value(base,F.Big.shl(x,k)),g,delta,
      Ratio.shift_value(x,base,k,delta,exact,Big.shl(x,k,base,wb,base_word,word,square,pos,limbs)),lo,hi))

def shift_ready(+base: Nat,+wb: Nat,+half: Nat,+x: List<&2,U32>,+g: Nat,+k: U32,+delta: Nat,
    exact: {U32.to_nat(k) == delta : Nat},radix: Radix<base,wb,half>,lo: N.le(L.pow2(g),Big.value(base,x)),
    hi: N.lt(Big.value(base,x),L.pow2(1n+g)),data: Canon.canonical(x,base) & Canon.canonical(x,base) & Big.limbs(x,base)) ->
    Interval<base,F.Big.shl(x,k),Nat.add(g,delta)>:
  (c,extra,limbs) = data
  shifted_proof(base,wb,half,x,g,k,delta,exact,radix,lo,hi,c,limbs)

def shift_interval(+base: Nat,+wb: Nat,+half: Nat,+x: List<&2,U32>,+g: Nat,+k: U32,+delta: Nat,
    exact: {U32.to_nat(k) == delta : Nat},radix: Radix<base,wb,half>,before: Interval<base,x,g>) ->
    Interval<base,F.Big.shl(x,k),Nat.add(g,delta)>:
  Interval{lo,hi,c} = before
  shift_ready(base,wb,half,x,g,k,delta,exact,radix,lo,hi,Digit.split(x,base,c))

def window_from_limits(+base: Nat,+wb: Nat,+half: Nat,+k: Nat,+d: List<&2,U32>,+s: List<&2,U32>,
    sub: Sub.Radix<base,wb>,word: {L.pow2(32n) == wb : Nat},half_word: {L.pow2(31n) == half : Nat},radix_word: {L.pow2(16n) == base : Nat},
    square: {wb == Nat.mul(base,base) : Nat},pos: N.lt(0n,base),cd: Canon.canonical(d,base),cs: Canon.canonical(s,base),sl: Big.limbs(s,base),
    k_fit: N.lt(2n+k,68n),limits: N.le(Nat.mul(Big.value(base,s),L.pow2(k)),Big.value(base,d)) & N.lt(Big.value(base,d),Nat.mul(Big.value(base,s),L.pow2(2n+k)))) ->
    Align.Division(wb,68n,k,Big.value(base,d),Big.value(base,s),F.Div.go(68n,F.Big.shl(s,67),d,F.W4{0,0,0,0})):
  (lo,hi) = limits
  Align.reader_window(d,s,base,wb,half,k,sub,word,half_word,radix_word,square,pos,k_fit,lo,hi,cd,cs,sl)

def window(+base: Nat,+wb: Nat,+half: Nat,+k: Nat,+d: List<&2,U32>,+s: List<&2,U32>,+n: Nat,+e: Nat,
    radix: Radix<base,wb,half>,k_fit: N.lt(2n+k,68n),+eq: {n == Nat.add(e,1n+k) : Nat},
    lo_d: N.le(L.pow2(n),Big.value(base,d)),hi_d: N.lt(Big.value(base,d),L.pow2(1n+n)),
    lo_s: N.le(L.pow2(e),Big.value(base,s)),hi_s: N.lt(Big.value(base,s),L.pow2(1n+e)),
    cd: Canon.canonical(d,base),s_data: Canon.canonical(s,base) & Canon.canonical(s,base) & Big.limbs(s,base)) ->
    Align.Division(wb,68n,k,Big.value(base,d),Big.value(base,s),F.Div.go(68n,F.Big.shl(s,67),d,F.W4{0,0,0,0})):
  Radix{+sub,square,half_word} = radix
  Sub.Radix{base_word,concrete,word,room,pos} = sub
  (cs,extra,sl) = s_data
  +de = Equal.trans(Nat,n,Nat.add(e,1n+k),1n+Nat.add(e,k),eq,N.add_succ(e,k))
  window_from_limits(base,wb,half,k,d,s,sub,word,half_word,base_word,square,pos,cd,cs,sl,k_fit,
    Align.aligned_interval(Big.value(base,d),Big.value(base,s),e,k,
      (%de : N.le(L.pow2(_),Big.value(base,d)); lo_d),(%de : N.lt(Big.value(base,d),L.pow2(1n+_)); hi_d),lo_s,hi_s))

def paired(+base: Nat,+wb: Nat,+half: Nat,+d: List<&2,U32>,+s: List<&2,U32>,+n: Nat,+e: Nat,
    radix: Radix<base,wb,half>,eq: {n == Nat.add(e,66n) : Nat},a: Interval<base,d,n>,b: Interval<base,s,e>) ->
    Align.Division(wb,68n,65n,Big.value(base,d),Big.value(base,s),F.Div.go(68n,F.Big.shl(s,67),d,F.W4{0,0,0,0})):
  Interval{lo_d,hi_d,cd} = a
  Interval{lo_s,hi_s,cs} = b
  window(base,wb,half,65n,d,s,n,e,radix,{==},eq,lo_d,hi_d,lo_s,hi_s,cd,Digit.split(s,base,cs))

type ReaderWindow<-base: Nat,-wb: Nat,-d: List<&2,U32>,-s: List<&2,U32>,-bd: U32,-bs: U32> is Type:
  Numerator{guard: {U32.is_ge(U32.add(bs,66),bd) == True{} : Bool},
    division: Align.Division(wb,68n,65n,Big.value(base,F.Big.shl(d,Shift.offset(True{},bd,bs))),Big.value(base,s),
      F.Div.go(68n,F.Big.shl(s,67),F.Big.shl(d,Shift.offset(True{},bd,bs)),F.W4{0,0,0,0}))}
  Denominator{guard: {U32.is_ge(U32.add(bs,66),bd) == False{} : Bool},
    division: Align.Division(wb,68n,65n,Big.value(base,d),Big.value(base,F.Big.shl(s,Shift.offset(False{},bd,bs))),
      F.Div.go(68n,F.Big.shl(F.Big.shl(s,Shift.offset(False{},bd,bs)),67),d,F.W4{0,0,0,0}))}

def prepared(left: Bool,+base: Nat,+wb: Nat,+half: Nat,+d: List<&2,U32>,+s: List<&2,U32>,+bd: U32,+bs: U32,+n: Nat,+e: Nat,
    +radix: Radix<base,wb,half>,guard: {U32.is_ge(U32.add(bs,66),bd) == left : Bool},
    gap: Shift.Gap<left,bd,bs,n,e>,a: Interval<base,d,n>,b: Interval<base,s,e>) -> ReaderWindow<base,wb,d,s,bd,bs>:
  match left gap:
    case True{} Shift.Gap{+k,exact,aligned}:
      +shift = Shift.offset(True{},bd,bs)
      Numerator{guard,paired(base,wb,half,F.Big.shl(d,shift),s,Nat.add(n,k),e,radix,aligned,shift_interval(base,wb,half,d,n,shift,k,exact,radix,a),b)}
    case False{} Shift.Gap{+k,exact,aligned}:
      +shift = Shift.offset(False{},bd,bs)
      Denominator{guard,paired(base,wb,half,d,F.Big.shl(s,shift),n,Nat.add(e,k),radix,aligned,a,shift_interval(base,wb,half,s,e,shift,k,exact,radix,b))}

def from_route(+base: Nat,+wb: Nat,+half: Nat,+d: List<&2,U32>,+s: List<&2,U32>,+bd: U32,+bs: U32,+n: Nat,+e: Nat,
    radix: Radix<base,wb,half>,r: Shift.Route<bd,bs,n,e>,a: Interval<base,d,n>,b: Interval<base,s,e>) -> ReaderWindow<base,wb,d,s,bd,bs>:
  Shift.Route{+left,guard,gap} = r
  prepared(left,base,wb,half,d,s,bd,bs,n,e,radix,guard,gap,a,b)

def from_bits(+base: Nat,+wb: Nat,+half: Nat,+d: List<&2,U32>,+s: List<&2,U32>,
    +radix: Radix<base,wb,half>,word: {L.pow2(32n) == wb : Nat},room: N.lt(Nat.add(U32.to_nat(F.Big.bits(s)),66n),wb),
    d_bits: Bits.Bits<base,d>,s_bits: Bits.Bits<base,s>,cd: Canon.canonical(d,base),cs: Canon.canonical(s,base)) ->
    ReaderWindow<base,wb,d,s,F.Big.bits(d),F.Big.bits(s)>:
  Bits.Bits{+n,ed,lo_d,hi_d} = d_bits
  Bits.Bits{+e,+es,lo_s,hi_s} = s_bits
  +fit : N.lt(Nat.add(1n+e,66n),wb) = (%es : N.lt(Nat.add(_,66n),wb); room)
  from_route(base,wb,half,d,s,F.Big.bits(d),F.Big.bits(s),n,e,radix,
    Shift.route(F.Big.bits(d),F.Big.bits(s),n,e,wb,word,ed,es,fit),Interval{lo_d,hi_d,cd},Interval{lo_s,hi_s,cs})

def checked_bits(+base: Nat,+wb: Nat,+half: Nat,+x: U32,+xs: List<&2,U32>,+y: U32,+ys: List<&2,U32>,
    +radix: Radix<base,wb,half>,room: N.lt(Nat.add(U32.to_nat(F.Big.bits(Con{y,ys})),66n),wb),
    d_fit: N.lt(Bits.total(List.length(&2,U32,Con{x,xs})),wb),
    s_fit: N.lt(Bits.total(List.length(&2,U32,Con{y,ys})),wb),
    cd: Canon.canonical(Con{x,xs},base) & Canon.canonical(Con{x,xs},base) & Big.limbs(Con{x,xs},base),
    cs: Canon.canonical(Con{y,ys},base) & Canon.canonical(Con{y,ys},base) & Big.limbs(Con{y,ys},base)) ->
    ReaderWindow<base,wb,Con{x,xs},Con{y,ys},F.Big.bits(Con{x,xs}),F.Big.bits(Con{y,ys})>:
  Radix{cfg,square,half_word} = radix
  Sub.Radix{+radix_word,concrete,+word,fit,pos} = cfg
  (d1,d2,dl) = cd
  (s1,s2,sl) = cs
  from_bits(base,wb,half,Con{x,xs},Con{y,ys},radix,word,room,
    Bits.bits(x,xs,base,wb,word,radix_word,d_fit,d1),Bits.bits(y,ys,base,wb,word,radix_word,s_fit,s1),d2,s2)

def checked(+base: Nat,+wb: Nat,+half: Nat,+x: U32,+xs: List<&2,U32>,+y: U32,+ys: List<&2,U32>,
    radix: Radix<base,wb,half>,room: N.lt(Nat.add(U32.to_nat(F.Big.bits(Con{y,ys})),66n),wb),
    d_fit: N.lt(Bits.total(List.length(&2,U32,Con{x,xs})),wb),
    s_fit: N.lt(Bits.total(List.length(&2,U32,Con{y,ys})),wb),
    cd: Canon.canonical(Con{x,xs},base),cs: Canon.canonical(Con{y,ys},base)) ->
    ReaderWindow<base,wb,Con{x,xs},Con{y,ys},F.Big.bits(Con{x,xs}),F.Big.bits(Con{y,ys})>:
  checked_bits(base,wb,half,x,xs,y,ys,radix,room,d_fit,s_fit,Digit.split(Con{x,xs},base,cd),Digit.split(Con{y,ys},base,cs))
