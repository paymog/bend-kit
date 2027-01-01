import Base
import ./f64.bend as F
import ./decimal-reader-positive-native-proof.bend as Native
import ./decimal-reader-positive-scale-proof.bend as Scale
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-limb-bound-proof.bend as Width
import ./decimal-positive-cut-proof.bend as Cut
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-scale-proof.bend as Limbs
import ./decimal-div-proof.bend as Copy
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(+e: Nat,+c: Nat,+value: Nat,+ceiling: Nat,exact: {value == Nat.mul(c,Nat.pow(5n,e)) : Nat},
    upper: N.lt(Nat.mul(c,Nat.pow(10n,e)),ceiling)) -> N.lt(value,ceiling):
  +f = Nat.pow(5n,e)
  +p = L.pow2(e)
  +a = Nat.mul(c,f)
  +b = Nat.mul(c,Nat.mul(f,p))
  +le : N.le(f,Nat.mul(f,p)) = (%N.mul_one(f) : N.le(_,Nat.mul(f,p)); N.mul_le_mul_left(1n,p,f,N.succ_le_of_lt(0n,p,Field.pow2_pos(e))))
  %Equal.sym(Nat,value,a,exact) : N.lt(_,ceiling)
  N.lt_of_le_of_lt(a,b,ceiling,N.mul_le_mul_left(f,Nat.mul(f,p),c,le),
    (%Scale.decimal_power(e) : N.lt(Nat.mul(c,_),ceiling); upper))

def count_bound(+radix: Nat,+xs: List<&2,U32>,+e: Nat,+c: Nat,+limit: Nat,pos: N.lt(0n,radix),
    can: Canon.canonical(xs,radix),radix_power: {Nat.pow(radix,64n) == limit : Nat},
    exact: {Big.value(radix,xs) == Nat.mul(c,Nat.pow(5n,e)) : Nat},upper: N.lt(Nat.mul(c,Nat.pow(10n,e)),limit)) -> N.le(Cut.count(xs),64n):
  Width.below(xs,radix,64n,pos,can,(%Equal.sym(Nat,Nat.pow(radix,64n),limit,radix_power) : N.lt(Big.value(radix,xs),_);
    scaled(e,c,Big.value(radix,xs),limit,exact,upper)))

def checked(+base: Nat,+radix: Nat,+s: U32,+e: U32,+d: List<&2,U32>,+goal: F.F64,
    +cfg: Native.Radix<base,radix>,complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    e_bound: N.le(U32.to_nat(e),310n),+space: N.lt(6569n,base),upper: N.lt(Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),L.pow2(1024n)),
    +eq: {Big.value(radix,F.Big.times(U32.to_nat(e),5,d)) == Nat.mul(Big.value(radix,d),Nat.pow(5n,U32.to_nat(e))) : Nat},
    can: Canon.canonical(F.Big.times(U32.to_nat(e),5,d),radix),again: Canon.canonical(F.Big.times(U32.to_nat(e),5,d),radix),
    limbs: Big.limbs(F.Big.times(U32.to_nat(e),5,d),radix),copy: Big.limbs(F.Big.times(U32.to_nat(e),5,d),radix),
    round: Raw.Replay(base,s,Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) ->
    {F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,d),e) == goal : F.F64}:
  Native.Words{word,radix_word,radix_eq,square,pos,wide} = cfg
  +n = U32.to_nat(e)
  +xs = F.Big.times(n,5,d)
  +count = Cut.count(xs)
  +a = Nat.add(n,Nat.mul(count,16n))
  +len = count_bound(radix,xs,n,Big.value(radix,d),L.pow2(1024n),pos,again,complete,eq,upper)
  +extent = N.add_le_add(n,Nat.mul(count,16n),310n,1024n,e_bound,N.mul_le_mul_right(count,64n,16n,len))
  Native.native(base,radix,s,xs,e,Big.value(radix,d),goal,cfg,
    N.lt_of_le_of_lt(count,6569n,base,N.le_trans(count,64n,6569n,len,{==}),space),
    N.lt_of_le_of_lt(Nat.add(a,5235n),6569n,base,N.add_le_add_right(a,1334n,5235n,extent),space),eq,can,limbs,copy,round)

def copied(+base: Nat,+radix: Nat,+s: U32,+e: U32,+d: List<&2,U32>,+goal: F.F64,
    cfg: Native.Radix<base,radix>,complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    e_bound: N.le(U32.to_nat(e),310n),space: N.lt(6569n,base),upper: N.lt(Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),L.pow2(1024n)),
    eq: {Big.value(radix,F.Big.times(U32.to_nat(e),5,d)) == Nat.mul(Big.value(radix,d),Nat.pow(5n,U32.to_nat(e))) : Nat},
    limbs: Big.limbs(F.Big.times(U32.to_nat(e),5,d),radix),
    can: Canon.canonical(F.Big.times(U32.to_nat(e),5,d),radix) & Canon.canonical(F.Big.times(U32.to_nat(e),5,d),radix) & Big.limbs(F.Big.times(U32.to_nat(e),5,d),radix),
    round: Raw.Replay(base,s,Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) ->
    {F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,d),e) == goal : F.F64}:
  (a,b,c) = can
  checked(base,radix,s,e,d,goal,cfg,complete,e_bound,space,upper,eq,a,b,limbs,c,round)
def opened(+base: Nat,+radix: Nat,+s: U32,+e: U32,+d: List<&2,U32>,+goal: F.F64,
    cfg: Native.Radix<base,radix>,complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    e_bound: N.le(U32.to_nat(e),310n),space: N.lt(6569n,base),upper: N.lt(Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),L.pow2(1024n)),
    numeric: Big.Times(U32.to_nat(e),5,d,radix),can: Canon.canonical(F.Big.times(U32.to_nat(e),5,d),radix),
    round: Raw.Replay(base,s,Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) ->
    {F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,d),e) == goal : F.F64}:
  (eq,limbs) = numeric
  +xs = F.Big.times(U32.to_nat(e),5,d)
  copied(base,radix,s,e,d,goal,cfg,complete,e_bound,space,upper,eq,limbs,Copy.split(xs,radix,can),round)


def scaled_entry(+base: Nat,+radix: Nat,+s: U32,+e: U32,+d: List<&2,U32>,+goal: F.F64,
    +cfg: Native.Radix<base,radix>,complete: {Nat.pow(radix,64n) == L.pow2(1024n) : Nat},
    +radix_rank: {L.pow2(16n) == radix : Nat},+five: N.le(5n,radix),e_bound: N.le(U32.to_nat(e),310n),
    space: N.lt(6569n,base),upper: N.lt(Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),L.pow2(1024n)),
    can: Canon.canonical(d,radix),limbs: Big.limbs(d,radix),
    round: Raw.Replay(base,s,Nat.mul(Big.value(radix,d),Nat.pow(10n,U32.to_nat(e))),1n,5235n,goal)) ->
    {F.Rd.pos(s,F.Big.times(U32.to_nat(e),5,d),e) == goal : F.F64}:
  Native.Words{+word,radix_word,radix_eq,+square,+pos,wide} = cfg
  +product = Equal.sym(Nat,Nat.mul(radix,radix),base,square)
  +n = U32.to_nat(e)
  opened(base,radix,s,e,d,goal,cfg,complete,e_bound,space,upper,
    Big.times(n,5,d,radix,base,radix_rank,word,product,five,pos,limbs),
    Limbs.times(n,5,d,radix,base,radix_rank,word,product,{==},five,pos,can),round)
