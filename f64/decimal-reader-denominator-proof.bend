import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Scale
import ./decimal-sub-proof.bend as Sub
import ./decimal-bits-proof.bend as Bits
import ./decimal-positive-cut-proof.bend as Power
import ./trunc-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def limbs(+m: U32) -> List<&2,U32>:
  F.Big.times(U32.to_nat(m),5,Con{1,Nil{}})

type Denominator<-base: Nat,-m: U32> is Type:
  Denominator{value: {Big.value(base,limbs(m)) == Nat.pow(5n,U32.to_nat(m)) : Nat},canonical: Canon.canonical(limbs(m),base)}

def from_times(+base: Nat,+m: U32,can: Canon.canonical(limbs(m),base),result: Big.Times(U32.to_nat(m),5,Con{1,Nil{}},base)) -> Denominator<base,m>:
  (value,valid) = result
  +p = Nat.pow(5n,U32.to_nat(m))
  Denominator{Equal.trans(Nat,Big.value(base,limbs(m)),Nat.mul(1n,p),p,value,N.one_mul(p)),can}

def exact(+base: Nat,+cap: Nat,+m: U32,r: Sub.Radix<base,cap>,+square: {cap == Nat.mul(base,base) : Nat},+five: N.le(5n,base)) -> Denominator<base,m>:
  Sub.Radix{+radix,concrete,+word,room,+pos} = r
  +one = N.lt_of_lt_of_le(1n,5n,base,{==},five)
  +unit : List<&2,U32> = Con{1,Nil{}}
  from_times(base,m,Scale.times(U32.to_nat(m),5,unit,base,cap,radix,word,square,{==},five,pos,(one,({==},Unit{}))),
    Big.times(U32.to_nat(m),5,unit,base,cap,radix,word,square,five,pos,(one,Unit{})))

def bits(+base: Nat,+cap: Nat,xs: List<&2,U32>,radix: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    space: N.lt(Bits.total(List.length(&2,U32,xs)),cap),pos: N.lt(0n,Big.value(base,xs)),can: Canon.canonical(xs,base)) -> Bits.Bits<base,xs>:
  match xs:
    case Nil{}: Empty.absurd(Bits.Bits<base,Nil{}>,T.false_true(pos))
    case Con{+x,+t}: Bits.bits(x,t,base,cap,word,radix,space,can)

def native_bits(+base: Nat,+cap: Nat,+m: U32,radix: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    room: N.lt(Bits.total(List.length(&2,U32,limbs(m))),cap),den: Denominator<base,m>) -> Bits.Bits<base,limbs(m)>:
  Denominator{value,can} = den
  +v = Big.value(base,limbs(m))
  +p = Nat.pow(5n,U32.to_nat(m))
  bits(base,cap,limbs(m),radix,word,room,
    (%Equal.sym(Nat,v,p,value) : N.lt(0n,_); Power.power_pos(U32.to_nat(m),5n,{==})),can)
