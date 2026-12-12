import Base
import ./f64.bend as F
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-native-binade-proof.bend as Native
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-floor-midpoint-proof.bend as Floor
import ./round-significand-proof.bend as Sig
import ./round-increment-proof.bend as Inc
import ./round-unit-add-proof.bend as U
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def floor_emit(+base: Nat,+lim: Nat,+s: U32,+target: F.W2,+goal: F.F64,+e: U32,
    rank: {U32.to_nat(e) == 4097n : Nat},emit: {Grid.packed(base,lim,s,4097,target) == goal : F.F64}) ->
    {Grid.packed(base,lim,s,e,target) == goal : F.F64}:
  +same = L.u32_to_nat_inj(e,4097,rank)
  %Equal.sym(U32,e,4097,same) : {Grid.packed(base,lim,s,_,target) == goal : F.F64}
  emit

def floor(+base: Nat,+lim: Nat,+s: U32,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+target: F.W2,+goal: F.F64,
    Dp: N.lt(0n,D),center: {Nat.add(a,1075n) == Nat.add(1n,q) : Nat},
    room: N.lt(Inc.decode(base,target),L.pow2(53n)),pos: N.lt(0n,Inc.decode(base,target)),
    inside: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    emit: {Grid.packed(base,lim,s,4097,target) == goal : F.F64}) -> Out.Ready<base,lim,s,C,D,goal>:
  (+lo,+hi) = inside
  +m = Inc.decode(base,target)
  Out.Built{Plan.GridPlan{target,a,q,1n,center,(lo,hi),
    Plan.Floor{{==},Plan.upper(Grid.even(base,target),m,C,D,a,q,53n,L.pow2(53n),{==},Dp,room,(lo,hi))},{==},
    e => rank => floor_emit(base,lim,s,target,goal,e,rank,emit)},N.succ_le_of_lt(0n,m,pos)}

def regular(+base: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},Dp: N.lt(0n,D),
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    above_floor: N.lt(1n,U32.to_nat(U.exp_word(h))),+finite: N.lt(U32.to_nat(U.exp_word(h)),2047n),
    lo: N.lt(L.pow2(52n),Inc.decode(base,F.W2{U.sig_word(h),l})),hi: N.lt(Inc.decode(base,F.W2{U.sig_word(h),l}),L.pow2(53n)),
    pos: N.lt(0n,Inc.decode(base,F.W2{U.sig_word(h),l})),
    inside: Mid.NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  (+inside_lo,+inside_hi) = inside
  +target : F.W2 = F.W2{U.sig_word(h),l}
  +ev = Grid.even(base,target)
  +m = Inc.decode(base,target)
  +be = U32.to_nat(U.exp_word(h))
  +band = Native.interior(ev,m,C,D,a,q,52n,Dp,lo,hi,(inside_lo,inside_hi))
  Out.Built{Plan.GridPlan{target,a,q,be,center,(inside_lo,inside_hi),Plan.Normal{band,N.le_of_lt(1n,be,above_floor)},N.le_of_lt_succ(be,2046n,finite),
    e => rank => Target.normal(base,lim,e,h,l,word,limit,finite,rank)},N.succ_le_of_lt(0n,m,pos)}

def subnormal(+base: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},zero: {U.exp_word(h) == 0 : U32},
    dp: N.lt(0n,D),center: {Nat.add(a,1075n) == Nat.add(1n,q) : Nat},
    bound: N.lt(Inc.decode(base,F.W2{Sig.fraction(h),l}),L.pow2(53n)),
    pos: N.lt(0n,Inc.decode(base,F.W2{Sig.fraction(h),l})),
    inside: Mid.NormalCell(Grid.even(base,F.W2{Sig.fraction(h),l}),Inc.decode(base,F.W2{Sig.fraction(h),l}),C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  floor(base,lim,Bits.sign(h),C,D,a,q,F.W2{Sig.fraction(h),l},F.F64{h,l},dp,center,bound,pos,inside,
    Floor.sub_emit(base,lim,h,l,word,limit,zero))

def min_normal(+base: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: U32,+l: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},+one: {U32.to_nat(U.exp_word(h)) == 1n : Nat},
    dp: N.lt(0n,D),center: {Nat.add(a,1075n) == Nat.add(1n,q) : Nat},
    bound: N.lt(Inc.decode(base,F.W2{U.sig_word(h),l}),L.pow2(53n)),
    pos: N.lt(0n,Inc.decode(base,F.W2{U.sig_word(h),l})),
    inside: Mid.NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  +word_exp = U32.to_nat(U.exp_word(h))
  floor(base,lim,Bits.sign(h),C,D,a,q,F.W2{U.sig_word(h),l},F.F64{h,l},dp,center,bound,pos,inside,
    Target.normal(base,lim,4097,h,l,word,limit,(%Equal.sym(Nat,word_exp,1n,one) : N.lt(_,2047n); {==}),
      (%Equal.sym(Nat,word_exp,1n,one) : {4097n == Nat.add(4096n,_) : Nat}; {==})))
