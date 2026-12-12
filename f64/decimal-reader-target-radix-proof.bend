import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Radix<-r: Nat,-base: Nat,-half: Nat,-lim: Nat> is Data:
  Radix{word: {L.pow2(32n) == base : Nat},half_word: {L.pow2(16n) == r : Nat},square: {Nat.mul(r,r) == base : Nat},rp: N.lt(0n,r),bp: N.lt(0n,base),
    twice: {Nat.double(half) == base : Nat},limit: {L.pow2(21n) == lim : Nat},lim_rank: {U32.to_nat(2097152) == lim : Nat},space: N.lt(6142n,base),
    carry: {Nat.mul(lim,base) == Nat.double(L.pow2(52n)) : Nat}}
