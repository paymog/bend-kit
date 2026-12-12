import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-normal-pack-proof.bend as Normal
import ./round-forward-finite-cases-proof.bend as Cases
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-binade-input-proof.bend as Binade
import ./round-forward-pack-position-proof.bend as Position
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-source-band-proof.bend as Source
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def field_exp(+s: Bool,+e: U32,+a: U32,+b: U32,bits: Bits.PackedBits<s,e,a,b>) ->
    {Fields.exponent(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == e : U32}:
  Bits.PackedBits{_,e_rank,_} = bits
  e_rank

def put(+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+hidden: Nat,+n: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+d: Nat,+bias: Nat,+mid: Nat,+fine: Nat,+coarse: Nat,
    basis: Cases.Basis<base,radix>,twice: {Nat.double(half) == base : Nat},+bits: Bits.PackedBits<s,U32.sub(e,4096),a,b>,
    ep: N.lt(0n,U32.to_nat(U32.sub(e,4096))),finite: N.lt(U32.to_nat(U32.sub(e,4096)),U32.to_nat(2047)),fit: N.le(U32.to_nat(U32.sub(e,4096)),2046n),
    alo: N.le(L.pow2(20n),U32.to_nat(a)),ahi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n))),rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    hidden_rank: {Inc.decode(base,F.W2{1048576,0}) == hidden : Nat},left: Source.Lower<e,n,d>,
    +exp: {U32.to_nat(e) == Nat.add(U32.to_nat(4096),U32.to_nat(U32.sub(e,4096))) : Nat},
    edge: {Nat.mul(hidden,L.pow2(coarse)) == L.pow2(116n) : Nat},floor: {Nat.add(U32.to_nat(4096),U32.to_nat(1)) == U32.to_nat(4097) : Nat},
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},+position: {Nat.add(coarse,U32.to_nat(4096)) == mid : Nat},
    stride: {Nat.add(fine,U32.to_nat(1)) == coarse : Nat},power: {L.pow2(coarse) == Nat.double(L.pow2(fine)) : Nat},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(coarse),d)),
    replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},True{}) : F.F64},high: {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool},
    nz: {Bool.and(U32.is_zero(a),U32.is_zero(b)) == False{} : Bool},wide: {U32.is_lt(a,1048576) == False{} : Bool}) -> M.rne_with(F.u01(s),C,D,z,o,radix,source):
  +x = U32.to_nat(e)
  +index = U32.sub(e,4096)
  +be = U32.to_nat(index)
  +h = F.F64.hi(F.F64.pack(F.u01(s),index,a,b))
  +step = Use.kept(F.u01(s),e,a,b,source,False{},False{},False{},replay,high,nz,wide)
  +symmetric = Position.position(coarse,x,U32.to_nat(0),x,U32.to_nat(4096),be,mid,N.add_zero(x),exp,position)
  +asym = Position.stationary(fine,x,U32.to_nat(1),coarse,U32.to_nat(4096),be,mid,stride,exp,position)
  Normal.put(Fields.near(h,b),base,half,radix,s,index,a,b,m,hidden,source,C,D,z,o,n,d,x,bias,mid,fine,coarse,basis,twice,
    Decode.from_normal(base,s,index,a,b,ep,finite,alo,ahi,bits),rank,hidden_rank,{==},
    gt => Binade.center(e,n,d,hidden,coarse,index,h,exp,floor,edge,left,field_exp(s,index,a,b,bits),gt),
    dp,Dp,ratio,fit,split,symmetric,asym,power,cell,step)
