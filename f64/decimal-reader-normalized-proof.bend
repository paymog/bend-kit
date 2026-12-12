import Base
import ./f64.bend as F
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-left-cell-proof.bend as Left
import ./decimal-norm-route-proof.bend as Route
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-retained-proof.bend as Round
import ./decimal-nearest-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./round-increment-proof.bend as Inc
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def remaining(+k: U32) -> Nat:
  Nat.sub(63n,U32.to_nat(k))

def product_at(+a: Nat,+k: Nat,+z: Nat,+h: Nat,+base: Nat,ea: {Nat.add(a,k) == z : Nat},eh: {L.pow2(z) == Nat.mul(h,base) : Nat}) ->
    {Nat.mul(L.pow2(a),L.pow2(k)) == Nat.mul(h,base) : Nat}:
  +mid = L.pow2(Nat.add(a,k))
  Equal.trans(Nat,Nat.mul(L.pow2(a),L.pow2(k)),mid,Nat.mul(h,base),
    Equal.sym(Nat,mid,Nat.mul(L.pow2(a),L.pow2(k)),Field.pow2_add(a,k)),
    (%Equal.sym(Nat,Nat.add(a,k),z,ea) : {L.pow2(_) == Nat.mul(h,base) : Nat}; eh))

def scaled_half(+k: U32,+base: Nat,+half: Nat,le: N.le(U32.to_nat(k),63n),eq: {L.pow2(63n) == Nat.mul(half,base) : Nat}) ->
    {Nat.mul(L.pow2(remaining(k)),L.pow2(U32.to_nat(k))) == Nat.mul(half,base) : Nat}:
  product_at(remaining(k),U32.to_nat(k),63n,half,base,N.sub_add_cancel(63n,U32.to_nat(k),le),eq)

type Constants<-base: Nat,-half: Nat,-lim: Nat> is Data:
  Constants{word: {L.pow2(32n) == base : Nat},twice: {Nat.double(half) == base : Nat},half_word: Replay.Half<half>,
    span: {L.pow2(63n) == Nat.mul(half,base) : Nat},lit: {U32.to_nat(2097152) == lim : Nat},limit: {L.pow2(U32.to_nat(21)) == lim : Nat},room: N.lt(lim,base)}

type Expected<-base: Nat,-lim: Nat,-s: U32,-e: U32,-k: U32,-n: Nat,-d: Nat,-r: Nat,-goal: F.F64> is Type:
  Expected{target: F.W2,
    cell: Cell.Cell(Bool.not(Cell.odd(Inc.decode(base,target))),Inc.decode(base,target),Nat.double(Nat.add(Nat.mul(n,d),r)),Nat.double(Nat.mul(L.pow2(remaining(k)),d))),
    emit: {Near.carry_of(s,e,target,Nat.is_lt(Inc.decode(base,target),Nat.mul(lim,base))) == goal : F.F64}}

def rank_of(+base: Nat,+half: Nat,+lim: Nat,+s: U32,+e: U32,+k: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+goal: F.F64,+c: Constants<base,half,lim>,
    shift: N.le(U32.to_nat(k),63n),d_pos: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    rank: {W.rank(F.W4.shl(w,k),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat},
    rounded: Round.Rounded(s,e,sticky,base,lim,F.W4.shl(w,k)),expected: Expected<base,lim,s,e,k,W.rank(w,base),d,r,goal>) ->
    {F.round.go(s,e,F.W4.shl(w,k),sticky) == goal : F.F64}:
  Constants{word,twice,half_word,span,unused,unused2,unused3} = c
  Expected{+target,cell,emit} = expected
  +m = Inc.decode(base,target)
  +x = F.W4.shl(w,k)
  Equal.trans(F.F64,F.round.go(s,e,x,sticky),Near.carry_of(s,e,target,Nat.is_lt(m,Nat.mul(lim,base))),goal,
    Left.packed(base,half,lim,s,e,target,x,sticky,W.rank(w,base),L.pow2(remaining(k)),L.pow2(U32.to_nat(k)),d,r,
      word,twice,half_word,scaled_half(k,base,half,shift,span),rank,Field.pow2_pos(remaining(k)),Field.pow2_pos(U32.to_nat(k)),d_pos,fit,loss,cell,rounded),emit)

def from_route(+base: Nat,+half: Nat,+lim: Nat,+source: F.F64,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+goal: F.F64,
    +c: Constants<base,half,lim>,d_pos: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    route: Route.Aligned<base,source,s,w,sticky,e>,expected: @+exp: U32 -> @+k: U32 -> Exp.Fits(e,k,exp) -> Expected<base,lim,s,exp,k,W.rank(w,base),d,r,goal>) ->
    {source == goal : F.F64}:
  Constants{+word,twice,half_word,span,+cut,+limit,+room} = c
  Route.Aligned{+exp,+k,count,+width,input,span_fit,exp_fit,+rank,step} = route
  +bound = Round.bound_aligned(w,base,lim,k,width,Nat.add(U32.to_nat(21),32n),span_fit,input,rank,
    Round.product_power(U32.to_nat(21),32n,lim,base,limit,word))
  %Equal.sym(F.F64,source,F.round.go(s,exp,F.W4.shl(w,k),sticky),step) : {_ == goal : F.F64}
  rank_of(base,half,lim,s,exp,k,w,sticky,d,r,goal,Constants{word,twice,half_word,span,cut,limit,room},
    N.le_trans(U32.to_nat(k),52n,63n,N.le_of_lt(U32.to_nat(k),52n,count),{==}),d_pos,fit,loss,rank,
    Round.round_from_rank(s,exp,sticky,base,lim,F.W4.shl(w,k),word,cut,limit,bound,room),expected(exp,k,exp_fit))
