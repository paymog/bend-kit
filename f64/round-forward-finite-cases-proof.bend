import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./round-forward-emitted-fields-proof.bend as Fields
import ./round-forward-finite-emit-proof.bend as Emit
import ./round-forward-pack-geometry-proof.bend as Geometry
import ./round-forward-output-window-proof.bend as Output
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-pack-consumer-proof.bend as Use
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-printer-packed-proof.bend as Packed
import ./round-increment-proof.bend as Inc
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Basis<-base: Nat,-radix: Nat> is Data:
  Basis{word: {L.pow2(32n) == base : Nat},digit: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},rp: N.lt(0n,radix)}

def symmetric(+base: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+be: U32,+even: Bool,+m: Nat,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+x: Nat,+bias: Nat,+mid: Nat,+k: Nat,+source: F.F64,
    basis: Basis<base,radix>,decoded: Fields.Decoded<base,s,e,a,b,be>,rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    adjust: {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),b) == 0 : U32},parity: {Packed.parity(b) == even : Bool},
    be_fit: N.le(U32.to_nat(be),2046n),dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},place: {Nat.add(Nat.add(k,x),U32.to_nat(0)) == Nat.add(mid,U32.to_nat(be)) : Nat},
    cell: Cell.Cell(even,m,Nat.double(n),Nat.mul(L.pow2(k),d)),step: {source == F.F64.pack(F.u01(s),e,a,b) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,z,o,radix,source):
  Basis{word,digit,square,rp} = basis
  +dest = F.F64.pack(F.u01(s),e,a,b)
  Use.move(F.u01(s),C,D,z,o,radix,source,dest,step,
    Emit.exact(base,radix,s,e,a,b,be,0,even,m,C,D,z,o,n,d,x,bias,mid,k,word,digit,square,rp,decoded,rank,adjust,parity,
      be_fit,{==},dp,Dp,ratio,split,place,Geometry.regular(even,m,n,d,k,cell)))

def asymmetric(+base: Nat,+radix: Nat,+s: Bool,+e: U32,+a: U32,+b: U32,+be: U32,+m: Nat,
    +C: Nat,+D: Nat,+z: Nat,+o: Nat,+n: Nat,+d: Nat,+x: Nat,+bias: Nat,+mid: Nat,+k: Nat,+source: F.F64,
    basis: Basis<base,radix>,decoded: Fields.Decoded<base,s,e,a,b,be>,rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},
    adjust: {Packed.adjust(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),b) == 1 : U32},parity: {Packed.parity(b) == True{} : Bool},
    be_fit: N.le(U32.to_nat(be),2046n),dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: Ledger.Exact(n,d,x,C,D,bias),
    split: {Nat.add(U32.to_nat(1075),mid) == bias : Nat},place: {Nat.add(Nat.add(k,x),U32.to_nat(1)) == Nat.add(mid,U32.to_nat(be)) : Nat},
    cell: Geometry.Margins(True{},m,n,d,k,U32.to_nat(1)),step: {source == F.F64.pack(F.u01(s),e,a,b) : F.F64}) ->
    M.rne_with(F.u01(s),C,D,z,o,radix,source):
  Basis{word,digit,square,rp} = basis
  +dest = F.F64.pack(F.u01(s),e,a,b)
  Use.move(F.u01(s),C,D,z,o,radix,source,dest,step,
    Emit.exact(base,radix,s,e,a,b,be,1,True{},m,C,D,z,o,n,d,x,bias,mid,k,word,digit,square,rp,decoded,rank,adjust,parity,
      be_fit,{==},dp,Dp,ratio,split,place,cell))
