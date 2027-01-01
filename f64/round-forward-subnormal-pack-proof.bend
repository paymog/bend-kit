import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-operand-proof.bend as Operand
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-finite-cases-proof.bend as Cases
import ./round-forward-pack-flags-proof.bend as Flags
import ./round-forward-pack-position-proof.bend as Position
import ./round-forward-pack-index-proof.bend as Index
import ./round-forward-pack-consumer-proof.bend as Use
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-nearest-proof.bend as Near
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def adjustment(+s: Bool,+a: U32,+b: U32,bits: Bits.PackedBits<s,0,a,b>) ->
    {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),0,a,b)),b) == 0 : U32}:
  Bits.PackedBits{_,exp,_} = bits
  +h = F.F64.hi(F.F64.pack(F.u01(s),0,a,b))
  Equal.cong(Bool,U32,F.u01,Fields.near(h,b),False{},Position.not_near(h,b,0,exp,{==}))

def exponent(+e: U32,floor: {e == 4097 : U32}) -> {U32.is_ge(U32.sub(e,4096),2047) == False{} : Bool}:
  +a = U32.is_ge(U32.sub(e,4096),2047)
  +b = U32.is_ge(U32.sub(4097,4096),2047)
  Equal.trans(Bool,a,b,False{},Equal.cong(U32,Bool,u => U32.is_ge(U32.sub(u,4096),2047),e,4097,floor),{==})

def put(+base: Nat,+half: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+m: Nat,+source: F.F64,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+bias: Nat,+mid: Nat,+k: Nat,
    basis: Cases.Basis<base,radix>,twice: {Nat.double(half) == base : Nat},+bp: N.lt(0n,base),
    +floor: {e == 4097 : U32},hidden: N.lt(U32.to_nat(a),L.pow2(20n)),+rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    +pos: N.lt(0n,m),nonzero: N.lt(0n,Near.rank(base,F.W2{a,b})),tiny: {U32.is_lt(a,1048576) == True{} : Bool},
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,U32.to_nat(e),C,D,bias),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},fixed: {Nat.add(Nat.add(k,U32.to_nat(4097)),U32.to_nat(0)) == Nat.add(mid,U32.to_nat(1)) : Nat},
    cell: Cell.Cell(Bool.not(Cell.odd(m)),m,Nat.double(n),Nat.mul(L.pow2(k),d)),replay: {source == Near.carry_of(F.u01(s),e,F.W2{a,b},True{}) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,z,o,radix,source):
  +bits = Bits.exact(s,0,a,b,Field.pow2_pos(11n))
  +place = Equal.trans(Nat,Nat.add(Nat.add(k,U32.to_nat(e)),U32.to_nat(0)),Nat.add(Nat.add(k,U32.to_nat(4097)),U32.to_nat(0)),Nat.add(mid,U32.to_nat(1)),
    Equal.cong(U32,Nat,u => Nat.add(Nat.add(k,U32.to_nat(u)),U32.to_nat(0)),e,4097,floor),fixed)
  +zero = Flags.zero_flag(base,a,b,m,False{},bp,rank,Operand.nat_nz(m,pos))
  +step = Use.kept(F.u01(s),e,a,b,source,False{},False{},True{},replay,exponent(e,floor),zero,tiny)
  +finite : N.lt(U32.to_nat(0),U32.to_nat(2047)) = (%L.u32_is_lt_nat(0,2047) : {_ == True{} : Bool}; {==})
  Cases.symmetric(base,radix,s,0,a,b,1,Bool.not(Cell.odd(m)),m,C,D,z,o,n,d,U32.to_nat(e),bias,mid,k,source,basis,
    Decode.from_sub(base,s,a,b,bp,hidden,nonzero,finite,bits),rank,adjustment(s,a,b,bits),Index.parity(base,half,a,b,m,twice,rank),
    {==},dp,Dp,ratio,split,place,cell,step)
