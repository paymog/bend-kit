import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-subnormal-proof.bend as Low
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-norm-route-proof.bend as Route
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-subnormal-route-proof.bend as Under
import ./decimal-under-proof.bend as UnderShift
import ./decimal-alignment-proof.bend as A
import ./decimal-neg-replay-proof.bend as Neg
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-quotient-top-proof.bend as Q
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type LowCell<-base: Nat,-lim: Nat,-s: U32,-e: U32,-numerator: Nat,-denominator: Nat,-goal: F.F64> is Type:
  LowCell{target: F.W2,
    cell: Cell.Cell(Bool.not(Cell.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(numerator),
      Nat.mul(Nat.mul(base,base),Nat.mul(Low.pad(e),denominator))),
    emit: {Near.carry_of(s,4097,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) == goal : F.F64}}

type Targets<-base: Nat,-lim: Nat,-s: U32,-e: U32,-n: Nat,-d: Nat,-goal: F.F64> is Type:
  Targets{small: {U32.is_lt(e,4097) == True{} : Bool} -> LowCell<base,lim,s,e,n,d,goal>,
    normal: {U32.is_lt(e,4097) == False{} : Bool} -> @+adjusted: U32 -> @+shift: U32 -> Exp.Fits(e,shift,adjusted) ->
      @+q: Nat -> @+r: Nat -> {Nat.add(Nat.mul(q,d),r) == n : Nat} -> Normal.Expected<base,lim,s,adjusted,shift,q,d,r,goal>}

def low(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+q: F.W4,+sticky: Bool,+n: Nat,+d: Nat,+r: Nat,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),d_pos: N.lt(0n,d),
    +test: {U32.is_lt(e,4097) == True{} : Bool},head: Q.Top<q>,eq: {Nat.add(Nat.mul(W.rank(q,base),d),r) == n : Nat},
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},inside: LowCell<base,lim,s,e,n,d,goal>) -> {F.under(s,e,q,sticky) == goal : F.F64}:
  Normal.Constants{unused,twice,half_word,span,cut,+power,room} = constants
  LowCell{+target,cell,emit} = inside
  +target_rank = Inc.decode(base,target)
  +done = Near.carry_of(s,4097,target,Nat.is_lt(target_rank,Nat.mul(lim,base)))
  +bp : N.lt(0n,base) = (%word : N.lt(0n,_); Field.pow2_pos(32n))
  +lp : N.le(1n,lim) = (%power : N.le(1n,_); N.succ_le_of_lt(0n,L.pow2(U32.to_nat(21)),Field.pow2_pos(U32.to_nat(21))))
  +inside : Cell.Cell(Bool.not(Cell.odd(target_rank)),target_rank,Nat.double(Nat.add(Nat.mul(W.rank(q,base),d),r)),Nat.mul(Nat.mul(base,base),Nat.mul(Low.pad(e),d))) = (
    %Equal.sym(Nat,Nat.add(Nat.mul(W.rank(q,base),d),r),n,eq) : Cell.Cell(Bool.not(Cell.odd(target_rank)),target_rank,Nat.double(_),Nat.mul(Nat.mul(base,base),Nat.mul(Low.pad(e),d)))
    cell)
  Equal.trans(F.F64,F.under(s,e,q,sticky),done,goal,
    Low.exact(base,half,lim,s,e,q,sticky,d,r,target,word,twice,half_word,half_pos,d_pos,fit,loss,inside,
      Under.compose(base,lim,s,e,q,sticky,word,cut,power,room,Under.input_bound(base,q,word,head),lp,
        UnderShift.shifted(base,s,e,q,sticky,test,word,bp))),emit)

def from_quotient(low_case: Bool,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+n: Nat,+d: Nat,+q: F.W4,+sticky: Bool,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    gate: {U32.is_lt(e,4097) == low_case : Bool},proof: A.Quotient<base,65n,n,d,q,sticky>,targets: Targets<base,lim,s,e,n,d,goal>) ->
    {F.under(s,e,q,sticky) == goal : F.F64}:
  match low_case proof targets:
    case True{} A.Quotient{lo,hi,+r,eq,+fit,loss} Targets{small,normal}:
      +go : {U32.is_lt(e,4097) == True{} : Bool} = gate
      +d_pos = N.lt_of_le_of_lt(0n,r,d,N.zero_le(r),fit)
      low(base,half,lim,s,e,q,sticky,n,d,r,goal,constants,word,half_pos,d_pos,go,Neg.word_top(base,q,word,lo,hi),eq,fit,loss,small(go))
    case False{} A.Quotient{lo,hi,+r,eq,+fit,loss} Targets{small,normal}:
      +go : {U32.is_lt(e,4097) == False{} : Bool} = gate
      +d_pos = N.lt_of_le_of_lt(0n,r,d,N.zero_le(r),fit)
      Normal.from_route(base,half,lim,F.under(s,e,q,sticky),s,e,q,sticky,d,r,goal,constants,d_pos,fit,loss,
        Route.reader_under(base,s,e,q,sticky,word,Neg.word_top(base,q,word,lo,hi),go),exp => k => rel => normal(go,exp,k,rel,W.rank(q,base),r,eq))

def divided_result(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+n: Nat,+d: Nat,+goal: F.F64,+fuel: Nat,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    out: F.W4 & Bool,proof: A.Division(base,fuel,65n,n,d,out),
    targets: Targets<base,lim,s,e,Nat.mul(L.pow2(fuel),n),Nat.mul(d,L.pow2(fuel)),goal>) ->
    {F.Rd.div.q(s,e,out) == goal : F.F64}:
  (+q,+sticky) = out
  from_quotient(U32.is_lt(e,4097),base,half,lim,s,e,Nat.mul(L.pow2(fuel),n),Nat.mul(d,L.pow2(fuel)),q,sticky,goal,
    constants,word,half_pos,{==},proof,targets)

def exact(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+u: List<&2,U32>,+v: List<&2,U32>,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    proof: A.Division(base,68n,65n,Big.value(radix,u),Big.value(radix,v),F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0})),
    targets: Targets<base,lim,s,e,Nat.mul(L.pow2(68n),Big.value(radix,u)),Nat.mul(Big.value(radix,v),L.pow2(68n)),goal>) ->
    {F.Rd.div(s,e,u,v) == goal : F.F64}:
  out : F.W4 & Bool = F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0})
  +n = Big.value(radix,u)
  +d = Big.value(radix,v)
  Equal.trans(F.F64,F.Rd.div(s,e,u,v),F.Rd.div.q(s,e,out),goal,{==},
    divided_result(base,half,lim,s,e,n,d,goal,68n,constants,word,half_pos,out,proof,targets))