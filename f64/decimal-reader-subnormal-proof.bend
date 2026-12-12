import Base
import ./f64.bend as F
import ./decimal-subnormal-route-proof.bend as Under
import ./decimal-reader-finish-proof.bend as Finish
import ./decimal-reader-round-cell-proof.bend as Cell
import ./decimal-reader-cell-proof.bend as C
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-residue-proof.bend as Residue
import ./decimal-retained-proof.bend as Round
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pad(+e: U32) -> Nat:
  L.pow2(U32.to_nat(U32.sub(4097,e)))

def replay_shift(+base: Nat,+half: Nat,+lim: Nat,+source: F.F64,+s: U32,+out_exp: U32,+scale: Nat,
    +w: F.W4,+sticky: Bool,+den: Nat,+r: Nat,+target: F.W2,+q: F.W4,+lost: Bool,word: {L.pow2(32n) == base : Nat},
    radix: {Nat.double(half) == base : Nat},half_word: Cell.Half<half>,half_pos: N.lt(0n,half),scale_pos: N.lt(0n,scale),den_pos: N.lt(0n,den),
    cell: C.Cell(Bool.not(C.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Cell.source(base,w,den,r)),Nat.mul(Nat.mul(base,base),Nat.mul(scale,den))),
    step: {source == F.round.go(s,out_exp,q,Bool.or(sticky,lost)) : F.F64},
    rounded: Round.Rounded(s,out_exp,Bool.or(sticky,lost),base,lim,q),shift: Residue.Shift<W.rank(q,base),W.rank(w,base),scale,den,r,sticky,lost>) ->
    {source == Near.carry_of(s,out_exp,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  Residue.Shift{+rem,eq,fit,loss} = shift
  +m = Inc.decode(base,target)
  +d = Nat.mul(scale,den)
  +input : Cell.Input(base,q,d,rem,m) = (%Equal.sym(Nat,Cell.source(base,q,d,rem),Cell.source(base,w,den,r),eq) :
    C.Cell(Bool.not(C.odd(m)),m,Nat.double(_),Nat.mul(Nat.mul(base,base),d)); cell)
  %Equal.sym(F.F64,source,F.round.go(s,out_exp,q,Bool.or(sticky,lost)),step) :
    {_ == Near.carry_of(s,out_exp,target,Nat.is_lt(m,Nat.mul(lim,base))) : F.F64}
  Finish.exact(base,half,lim,s,out_exp,target,q,Bool.or(sticky,lost),d,rem,word,radix,half_word,half_pos,
    Grid.mul_pos(scale,den,scale_pos,den_pos),fit,loss,input,rounded)

def exact_after(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+den: Nat,+r: Nat,+target: F.W2,+q: F.W4,+lost: Bool,
    +word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Cell.Half<half>,
    half_pos: N.lt(0n,half),den_pos: N.lt(0n,den),
    cell: C.Cell(Bool.not(C.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Cell.source(base,w,den,r)),Nat.mul(Nat.mul(base,base),Nat.mul(pad(e),den))),
    step: {F.under(s,e,w,sticky) == F.round.go(s,4097,q,Bool.or(sticky,lost)) : F.F64},
    rounded: Round.Rounded(s,4097,Bool.or(sticky,lost),base,lim,q),shift: Residue.Shift<W.rank(q,base),W.rank(w,base),pad(e),den,r,sticky,lost>) ->
    {F.under(s,e,w,sticky) == Near.carry_of(s,4097,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  replay_shift(base,half,lim,F.under(s,e,w,sticky),s,4097,pad(e),w,sticky,den,r,target,q,lost,word,radix,half_word,
    half_pos,Field.pow2_pos(U32.to_nat(U32.sub(4097,e))),den_pos,cell,step,rounded,shift)

def exact(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+den: Nat,+r: Nat,+target: F.W2,
    +word: {L.pow2(32n) == base : Nat},radix: {Nat.double(half) == base : Nat},half_word: Cell.Half<half>,
    half_pos: N.lt(0n,half),+den_pos: N.lt(0n,den),fit: N.lt(r,den),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cell: C.Cell(Bool.not(C.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Cell.source(base,w,den,r)),Nat.mul(Nat.mul(base,base),Nat.mul(pad(e),den))),
    route: Under.RoundedUnder<base,lim,s,e,w,sticky>) ->
    {F.under(s,e,w,sticky) == Near.carry_of(s,4097,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) : F.F64}:
  Under.RoundedUnder{+q,+lost,+k,rank,h_fit,h_loss,step,rounded} = route
  exact_after(base,half,lim,s,e,w,sticky,den,r,target,q,lost,word,radix,half_word,half_pos,den_pos,cell,step,rounded,
    Residue.shifted(W.rank(q,base),W.rank(w,base),pad(e),den,r,k,sticky,lost,rank,h_fit,fit,den_pos,h_loss,loss))
