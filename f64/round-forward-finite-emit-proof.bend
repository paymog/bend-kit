import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-emitted-fields-proof.bend as Fields
import ./round-forward-finite-pack-proof.bend as Finite
import ./round-forward-output-window-proof.bend as Output
import ./round-forward-pack-geometry-proof.bend as Geometry
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-printer-fields-proof.bend as Decoded
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-print-scale-proof.bend as Sc
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def coefficient(+base: Nat,+h: U32,+a: U32,+b: U32,+m: Nat,hi: {Decoded.high(h) == a : U32},
    rank: {Inc.decode(base,F.W2{a,b}) == m : Nat}) -> {Inc.decode(base,F.W2{Decoded.high(h),b}) == m : Nat}:
  Equal.trans(Nat,Inc.decode(base,F.W2{Decoded.high(h),b}),Inc.decode(base,F.W2{a,b}),m,
    Equal.cong(U32,Nat,u => Inc.decode(base,F.W2{u,b}),Decoded.high(h),a,hi),rank)

def offset_at(+be: U32,+center: U32,known: Offset.Offset<be,center,U32.is_ge(be,center)>) ->
    {Nat.add(Offset.plus(be,center),U32.to_nat(center)) == Nat.add(U32.to_nat(be),Offset.minus(be,center)) : Nat}:
  Offset.Offset{ledger,_,_} = known
  +q = Offset.minus(be,center)
  +e = U32.to_nat(be)
  Equal.trans(Nat,Nat.add(Offset.plus(be,center),U32.to_nat(center)),Nat.add(q,e),Nat.add(e,q),ledger,N.add_comm(q,e))

def seed_at(+base: Nat,+radix: Nat,+h: U32,+a: U32,+b: U32,+m: Nat,+be: U32,+t: U32,
    +word: {L.pow2(32n) == base : Nat},digit: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},rp: N.lt(0n,radix),
    biased: {Decoded.biased(h) == be : U32},coeff: {Decoded.high(h) == a : U32},rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    adjust: {Packed.adjust(h,b) == t : U32},be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n)) ->
    {Print.seed(radix,Packed.coeff(h,b),Decoded.biased(h),Packed.adjust(h,b)) ==
      Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t)) : Sc.Ratio}:
  +value = Output.coefficient(radix,base,h,b,m,word,digit,square,rp,coefficient(base,h,a,b,m,coeff,rank))
  Output.seed(radix,base,h,b,m,be,t,value,biased,adjust,be_fit,t_fit,word)

def from_field(+base: Nat,+radix: Nat,+s: U32,+h: U32,+a: U32,+b: U32,+be: U32,+t: U32,+even: Bool,+m: Nat,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+x: Nat,+bias: Nat,+mid: Nat,+k: Nat,
    word: {L.pow2(32n) == base : Nat},digit: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},rp: N.lt(0n,radix),
    sign: {Bits.sign(h) == s : U32},finite: {M.exponent_all(h) == False{} : Bool},nonzero: {Packed.zero(h,b) == False{} : Bool},
    biased: {Decoded.biased(h) == be : U32},coeff: {Decoded.high(h) == a : U32},rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    adjust: {Packed.adjust(h,b) == t : U32},parity: {Packed.parity(b) == even : Bool},
    be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: Ledger.Exact(n,d,x,C,D,bias),split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},
    position: {Nat.add(Nat.add(k,x),U32.to_nat(t)) == Nat.add(mid,U32.to_nat(be)) : Nat},
    cell: Geometry.Margins(even,m,n,d,k,U32.to_nat(t))) -> M.rne_with(s,C,D,z,o,radix,F.F64{h,b}):
  +p = Offset.plus(be,1075)
  +q = Offset.minus(be,1075)
  +u = U32.to_nat(t)
  +geometry = Output.delta(U32.to_nat(be),U32.to_nat(1075),q,p,u,k,x,bias,mid,offset_at(be,1075,Offset.exact(be,1075)),split,position)
  +seed = seed_at(base,radix,h,a,b,m,be,t,word,digit,square,rp,biased,coeff,rank,adjust,be_fit,t_fit)
  Finite.exact(s,h,b,C,D,z,o,radix,even,m,p,Nat.add(q,u),u,n,d,x,bias,k,sign,finite,nonzero,parity,seed,dp,Dp,ratio,geometry,cell)

def exact(+base: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+be: U32,+t: U32,+even: Bool,+m: Nat,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+x: Nat,+bias: Nat,+mid: Nat,+k: Nat,
    +word: {L.pow2(32n) == base : Nat},digit: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},rp: N.lt(0n,radix),
    decode: Fields.Decoded<base,s,e,a,b,be>,rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    adjust: {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),b) == t : U32},parity: {Packed.parity(b) == even : Bool},
    be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n),dp: N.lt(0n,d),Dp: N.lt(0n,D),
    ratio: Ledger.Exact(n,d,x,C,D,bias),split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},
    position: {Nat.add(Nat.add(k,x),U32.to_nat(t)) == Nat.add(mid,U32.to_nat(be)) : Nat},
    cell: Geometry.Margins(even,m,n,d,k,U32.to_nat(t))) -> M.rne_with(F.u01(s),C,D,z,o,radix,F.F64.pack(F.u01(s),e,a,b)):
  Fields.Decoded{sign,finite,nonzero,biased,coeff} = decode
  +h = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
  from_field(base,radix,F.u01(s),h,a,b,be,t,even,m,C,D,z,o,n,d,x,bias,mid,k,word,digit,square,rp,
    sign,finite,nonzero,biased,coeff,rank,adjust,parity,be_fit,t_fit,dp,Dp,ratio,split,position,cell)
