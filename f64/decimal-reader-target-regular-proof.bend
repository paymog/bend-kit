import Base
import ./f64.bend as F
import ./decimal-reader-target-bits-proof.bend as PackedBits
import ./decimal-reader-target-seed-proof.bend as Seed
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-reader-right-midpoint-proof.bend as Cell
import ./round-unit-add-proof.bend as U
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as Inc
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room(+base: Nat,+head: U32,+l: U32,+max: Nat,+cap: Nat,word: {L.pow2(32n) == base : Nat},
    hi: N.lt(U32.to_nat(head),max),rank: {Nat.mul(max,base) == cap : Nat}) -> N.lt(Inc.decode(base,F.W2{head,l}),cap):
  Packed.rank_room(U32.to_nat(head),U32.to_nat(l),base,max,cap,(%word : N.lt(U32.to_nat(l),_); L.u32_to_nat_lt(l)),hi,rank)

def cell(+radix: Nat,+base: Nat,+half: Nat,+h: U32,+l: U32,+head: U32,+C: Nat,+D: Nat,+be: U32,
    word: {L.pow2(32n) == base : Nat},twice: {Nat.double(half) == base : Nat},bound: N.le(U32.to_nat(be),2046n),
    rank: {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{head,l}) : Nat},
    proof: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,be,0),C,D)) ->
    Cell.NormalCell(Grid.even(base,F.W2{head,l}),Inc.decode(base,F.W2{head,l}),C,D,Offset.plus(be,1075),Offset.minus(be,1075)):
  +m = Inc.decode(base,F.W2{head,l})
  Seed.sym(base,head,l,m,C,D,Offset.plus(be,1075),Offset.minus(be,1075),PackedBits.parity(base,half,head,l,twice),
    Seed.shifted(radix,base,h,l,be,0,m,C,D,word,bound,{==},rank,proof))
