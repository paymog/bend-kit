import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-finite-cases-proof.bend as Cases
import ./round-forward-pack-geometry-proof.bend as Geometry
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-nearest-proof.bend as Near
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def adjust_at(+h: U32,+e: U32,exponent: {Fields.exponent(h) == e : U32},fraction: {Sig.fraction(h) == 0 : U32},gt: {U32.is_gt(e,1) == True{} : Bool}) ->
    {Packed.adjust(h,0) == 1 : U32}:
  +near : {Fields.near(h,0) == True{} : Bool} = (
    %Equal.sym(U32,Sig.fraction(h),0,fraction) : {Bool.and(Bool.and(U32.is_zero(_),U32.is_zero(0)),U32.is_gt(Fields.exponent(h),1)) == True{} : Bool}
    %Equal.sym(U32,Fields.exponent(h),e,exponent) : {U32.is_gt(_,1) == True{} : Bool}
    gt)
  Equal.cong(Bool,U32,F.u01,Fields.near(h,0),True{},near)

def adjust(+s: Bool,+e: U32,gt: {U32.is_gt(e,1) == True{} : Bool},bits: Bits.PackedBits<s,e,1048576,0>) ->
    {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),e,1048576,0)),0) == 1 : U32}:
  Bits.PackedBits{_,ex,frac} = bits
  adjust_at(F.F64.hi(F.F64.pack(F.u01(s),e,1048576,0)),e,ex,frac,gt)

def put(+base: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+hidden: Nat,+chosen: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+bias: Nat,+mid: Nat,+k: Nat,
    basis: Cases.Basis<base,radix>,decoded: Decode.Decoded<base,s,U32.sub(U32.add(e,1),4096),1048576,0,U32.sub(U32.add(e,1),4096)>,
    adjust_one: {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),U32.sub(U32.add(e,1),4096),1048576,0)),0) == 1 : U32},
    rank: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat},spread: {Nat.double(hidden) == chosen : Nat},
    fit: N.le(U32.to_nat(U32.sub(U32.add(e,1),4096)),2046n),dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},
    place: {Nat.add(Nat.add(k,U32.to_nat(e)),U32.to_nat(1)) == Nat.add(mid,U32.to_nat(U32.sub(U32.add(e,1),4096))) : Nat},
    cell: Cell.Cell(True{},chosen,Nat.double(n),Nat.mul(L.pow2(k),d)),replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},False{}) : F.F64},
    no_ov: {U32.is_ge(U32.sub(U32.add(e,1),4096),2047) == False{} : Bool}) -> M.rne_with(F.u01(s),C,D,z,o,radix,source):
  +exp = U32.sub(U32.add(e,1),4096)
  +step = Use.bumped(F.u01(s),e,a,b,source,False{},replay,no_ov)
  Cases.asymmetric(base,radix,s,exp,1048576,0,exp,hidden,C,D,z,o,n,d,U32.to_nat(e),bias,mid,k,source,basis,decoded,rank,adjust_one,{==},
    fit,dp,Dp,ratio,split,place,Geometry.carried(hidden,chosen,n,d,k,spread,cell),step)
