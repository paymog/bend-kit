import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as Q
import ./sqrt-advance-word-proof.bend as Digits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def push_spill(+base: Nat,+hi: Nat,+loss: Nat,+lo: Nat) ->
    {Q.push(base,Nat.add(hi,loss),lo) == Nat.add(Q.push(base,hi,lo),Nat.mul(loss,base)) : Nat}:
  +h = Nat.mul(hi,base)
  +s = Nat.mul(loss,base)
  %Equal.sym(Nat,Nat.mul(Nat.add(hi,loss),base),Nat.add(h,s),N.add_mul(hi,loss,base)) :
    {Nat.add(_,lo) == Nat.add(Nat.add(h,lo),s) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(h,s),lo),Nat.add(h,Nat.add(s,lo)),N.add_assoc(h,s,lo)) :
    {_ == Nat.add(Nat.add(h,lo),s) : Nat}
  %Equal.sym(Nat,Nat.add(s,lo),Nat.add(lo,s),N.add_comm(s,lo)) : {Nat.add(h,_) == Nat.add(Nat.add(h,lo),s) : Nat}
  N.add_assoc_sym(h,lo,s)

def extend(+base: Nat,+hi: Nat,+lo: U32,+tail: Nat,+loss: Nat,+carry: Bool,+inword: U32,
    width: {L.pow2(32n) == base : Nat},inbit: {inword == F.u01(carry) : U32},
    prior: {Nat.add(tail,loss) == L.bit(Q.top_u32(lo),hi) : Nat}) ->
    {Nat.add(Q.push(base,tail,U32.to_nat(U32.or(U32.shln(lo,1n),inword))),Nat.mul(loss,base)) == L.bit(carry,Q.push(base,hi,U32.to_nat(lo))) : Nat}:
  +w = U32.to_nat(U32.or(U32.shln(lo,1n),inword))
  +with_spill = Q.push(base,Nat.add(tail,loss),w)
  +col = Nat.add(Q.push(base,tail,w),Nat.mul(loss,base))
  Equal.trans(Nat,col,with_spill,L.bit(carry,Q.push(base,hi,U32.to_nat(lo))),
    Equal.sym(Nat,with_spill,col,push_spill(base,tail,loss,w)),Q.stack_limb(hi,lo,Nat.add(tail,loss),carry,inword,base,width,prior,inbit))

def first(+a: U32,+b: U32,+base: Nat,width: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(U32.to_nat(U32.or(U32.shln(a,1n),U32.shrn(b,31n))),L.scale(Q.top_u32(a),base)) == L.bit(Q.top_u32(b),U32.to_nat(a)) : Nat}:
  %Equal.sym(U32,U32.shrn(b,31n),F.u01(Q.top_u32(b)),Q.top_word(b)) :
    {Nat.add(U32.to_nat(U32.or(U32.shln(a,1n),_)),L.scale(Q.top_u32(a),base)) == L.bit(Q.top_u32(b),U32.to_nat(a)) : Nat}
  Q.one_shift(a,Q.top_u32(b),base,width)

def end_limb(+base: Nat,+hi: Nat,+d: U32,+tail: Nat,+loss: Nat,width: {L.pow2(32n) == base : Nat},
    prior: {Nat.add(tail,loss) == L.bit(Q.top_u32(d),hi) : Nat}) ->
    {Nat.add(Q.push(base,tail,U32.to_nat(U32.shln(d,1n))),Nat.mul(loss,base)) == Nat.double(Q.push(base,hi,U32.to_nat(d))) : Nat}:
  +s = U32.shln(d,1n)
  %Digits.or_zero(s) : {Nat.add(Q.push(base,tail,U32.to_nat(_)),Nat.mul(loss,base)) == Nat.double(Q.push(base,hi,U32.to_nat(d))) : Nat}
  extend(base,hi,d,tail,loss,False{},0,width,{==},prior)

def capacity(+base: Nat) -> Nat: Nat.mul(Nat.mul(Nat.mul(base,base),base),base)

def spill(bit: Bool,+base: Nat) ->
    {Nat.mul(Nat.mul(Nat.mul(L.scale(bit,base),base),base),base) == L.scale(bit,capacity(base)) : Nat}:
  match bit:
    case False{}: {==}
    case True{}: {==}

def once(w: F.W4,+base: Nat,+width: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Q.rank(F.W4.shl1(w),base),L.scale(Q.top_u32(Q.high_word(w)),capacity(base))) == Nat.double(Q.rank(w,base)) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +a1 = U32.to_nat(U32.or(U32.shln(a,1n),U32.shrn(b,31n)))
      +b1 = U32.to_nat(U32.or(U32.shln(b,1n),U32.shrn(c,31n)))
      +c1 = U32.to_nat(U32.or(U32.shln(c,1n),U32.shrn(d,31n)))
      +ab = Q.push(base,U32.to_nat(a),U32.to_nat(b))
      +abc = Q.push(base,ab,U32.to_nat(c))
      +ab1 = Q.push(base,a1,b1)
      +abc1 = Q.push(base,ab1,c1)
      +loss = L.scale(Q.top_u32(a),base)
      +loss2 = Nat.mul(loss,base)
      +loss3 = Nat.mul(loss2,base)
      +first = first(a,b,base,width)
      +next = extend(base,U32.to_nat(a),b,a1,loss,Q.top_u32(c),U32.shrn(c,31n),width,Q.top_word(c),first)
      +third = extend(base,ab,c,ab1,loss2,Q.top_u32(d),U32.shrn(d,31n),width,Q.top_word(d),next)
      %spill(Q.top_u32(a),base) : {Nat.add(Q.rank(F.W4.shl1(F.W4{a,b,c,d}),base),_) == Nat.double(Q.rank(F.W4{a,b,c,d},base)) : Nat}
      end_limb(base,abc,d,abc1,loss3,width,third)
