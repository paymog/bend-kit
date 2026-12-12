import Base
import ./f64.bend as F
import ./decimal-under-proof.bend as Under
import ./decimal-floor-norm-proof.bend as Floor
import ./decimal-retained-proof.bend as Round
import ./decimal-quotient-word-proof.bend as W
import ./decimal-quotient-top-proof.bend as Q
import ./decimal-large-shift-proof.bend as Large
import ./round-adjust-compose-proof.bend as Constants
import ./round-remainder-proof.bend as Rem
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def input_bound(+base: Nat,w: F.W4,+word: {L.pow2(32n) == base : Nat},head: Q.Top<w>) ->
    N.lt(W.rank(w,base),Nat.mul(Nat.mul(base,base),base)):
  Q.Top{+b,+c,+d,form,lo,hi} = head
  +p = Nat.mul(base,base)
  +tail = W.push(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d))
  %Equal.sym(F.W4,w,F.W4{0,b,c,d},form) : N.lt(W.rank(_,base),Nat.mul(p,base))
  %Equal.sym(Nat,W.rank(F.W4{0,b,c,d},base),Nat.add(Nat.mul(0n,Nat.mul(p,base)),tail),
      Large.group_three(base,0n,U32.to_nat(b),U32.to_nat(c),U32.to_nat(d))) : N.lt(_,Nat.mul(p,base))
  %Equal.sym(Nat,Nat.mul(0n,Nat.mul(p,base)),0n,N.zero_mul(Nat.mul(p,base))) : N.lt(Nat.add(_,tail),Nat.mul(p,base))
  Rem.rem_lt(base,W.push(base,U32.to_nat(b),U32.to_nat(c)),U32.to_nat(d),p,Large.push_room(base,b,c,word),Large.limb_room(base,d,word))

def div_le(+n: Nat,+q: Nat,+r: Nat,+scale: Nat,pos: N.lt(0n,scale),balance: {Nat.add(Nat.mul(q,scale),r) == n : Nat}) -> N.le(q,n):
  +t = Nat.mul(q,scale)
  +scaled : N.le(q,t) = (%N.mul_one(q) : N.le(_,t); N.mul_le_mul_left(1n,scale,q,N.succ_le_of_lt(0n,scale,pos)))
  %balance : N.le(q,_)
  N.le_trans(q,t,Nat.add(t,r),scaled,N.le_add_right(t,r))

def rank_to_zero(+base: Nat,+w: F.W4,fit: N.lt(W.rank(w,base),Nat.mul(Nat.mul(base,base),base))) -> Round.High(1n,w):
  +k = Nat.mul(Nat.mul(base,base),base)
  Round.from_rank(base,1n,w,(%Equal.sym(Nat,Nat.mul(1n,k),k,N.one_mul(k)) : N.lt(W.rank(w,base),_); fit))

type RoundedUnder<-base: Nat,-limit: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool> is Type:
  RoundedUnder{shifted: F.W4,lost: Bool,rem: Nat,
    rank: {Nat.add(Nat.mul(W.rank(shifted,base),L.pow2(U32.to_nat(U32.sub(4097,e)))),rem) == W.rank(w,base) : Nat},
    rem_fit: N.lt(rem,L.pow2(U32.to_nat(U32.sub(4097,e)))),loss: {lost == Nat.is_lt(0n,rem) : Bool},
    step: {F.under(s,e,w,sticky) == F.round.go(s,4097,shifted,Bool.or(sticky,lost)) : F.F64},
    exact: Round.Rounded(s,4097,Bool.or(sticky,lost),base,limit,shifted)}

def floor_step(+base: Nat,+s: U32,+q: F.W4,+sticky: Bool,word: {L.pow2(32n) == base : Nat},high: Round.High(1n,q)) ->
    {F.norm.go(F.Norm{s,4097,q,sticky}) == F.round.go(s,4097,q,sticky) : F.F64}:
  match q:
    case F.W4{+a,+b,+c,+d}:
      +zero = N.le_antisymm(U32.to_nat(a),0n,N.le_of_lt_succ(U32.to_nat(a),0n,high),N.zero_le(U32.to_nat(a)))
      %Equal.sym(U32,a,0,L.u32_to_nat_inj(a,0,zero)) :
        {F.norm.go(F.Norm{s,4097,F.W4{_,b,c,d},sticky}) == F.round.go(s,4097,F.W4{_,b,c,d},sticky) : F.F64}
      Floor.low_word(base,s,b,c,d,sticky,word)

def compose(+base: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+word: {L.pow2(32n) == base : Nat},
    cut: {U32.to_nat(2097152) == limit : Nat},power: {L.pow2(U32.to_nat(21)) == limit : Nat},room: N.lt(limit,base),
    fit: N.lt(W.rank(w,base),Nat.mul(Nat.mul(base,base),base)),+one: N.le(1n,limit),shifted: Under.Shifted<base,s,e,w,sticky>) ->
    RoundedUnder<base,limit,s,e,w,sticky>:
  Under.Shifted{+q,+lost,+r,+rank,r_fit,loss,step} = shifted
  +p = Nat.mul(Nat.mul(base,base),base)
  +input = W.rank(w,base)
  +output = W.rank(q,base)
  +k = U32.to_nat(U32.sub(4097,e))
  +z = Bool.or(sticky,lost)
  +low = N.lt_of_le_of_lt(output,input,p,div_le(input,output,r,L.pow2(k),Field.pow2_pos(k),rank),fit)
  +bound = N.lt_of_lt_of_le(output,p,Nat.mul(limit,p),low,(%N.one_mul(p) : N.le(_,Nat.mul(limit,p)); N.mul_le_mul_right(1n,limit,p,one)))
  RoundedUnder{q,lost,r,rank,r_fit,loss,
    Equal.trans(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,4097,q,z}),F.round.go(s,4097,q,z),step,floor_step(base,s,q,z,word,rank_to_zero(base,q,low))),
    Round.round_from_rank(s,4097,z,base,limit,q,word,cut,power,bound,room)}

def reader(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+word: {L.pow2(32n) == base : Nat},low: {U32.is_lt(e,4097) == True{} : Bool},
    pos: N.lt(0n,base),head: Q.Top<w>) -> RoundedUnder<base,L.pow2(U32.to_nat(21)),s,e,w,sticky>:
  compose(base,L.pow2(U32.to_nat(21)),s,e,w,sticky,word,
    Round.cut_at(21n,U32.to_nat(21),{==},Constants.upper_word_pow()),{==},Round.radix_room(U32.to_nat(21),32n,base,word,{==}),
    input_bound(base,w,word,head),N.succ_le_of_lt(0n,L.pow2(U32.to_nat(21)),Field.pow2_pos(U32.to_nat(21))),Under.shifted(base,s,e,w,sticky,low,word,pos))
