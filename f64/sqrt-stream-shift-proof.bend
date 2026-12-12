import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as Q
import ./sqrt-advance-word-proof.bend as Digits
import ./sqrt-advance-proof.bend as Advance
import ./sqrt-restoring-math-proof.bend as Math
import ./trunc-order-bits.bend as Order
import ../bits/field-proof.bend as Field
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

def top_pair(+n: Nat,+incoming: Bool,w: Word(1n+1n+n)) ->
    {Field.high(1n+1n+n,n,w) ==
      L.bit(Order.top(1n+n,Word.shl.put(1n+1n+n,incoming,w)),L.scale(Order.top(1n+n,w),1n)) : Nat}:
  match n w:
    case 0n WCon{False{},WCon{False{},WNil{}}}: {==}
    case 0n WCon{True{},WCon{False{},WNil{}}}: {==}
    case 0n WCon{False{},WCon{True{},WNil{}}}: {==}
    case 0n WCon{True{},WCon{True{},WNil{}}}: {==}
    case 1n+p WCon{b,t}: top_pair(p,b,t)

def digit_at(+a: U32,+b: U32) ->
    {U32.to_nat(U32.shrn(a,30n)) == L.bit(Q.top_u32(U32.or(U32.shln(a,1n),U32.shrn(b,31n))),L.scale(Q.top_u32(a),1n)) : Nat}:
  match a:
    case U32{+w}:
      +x : U32 = U32{w}
      +top = Q.top_u32(x)
      +carry = Q.top_u32(b)
      +s = U32.or(U32.shln(x,1n),U32.shrn(b,31n))
      +put : U32 = U32{Word.shl.put(32n,carry,w)}
      +eq : {s == put : U32} =
        (%Equal.sym(U32,U32.shrn(b,31n),F.u01(carry),Q.top_word(b)) : {U32.or(U32.shln(x,1n),_) == put : U32}; Q.inserted(carry,w))
      +high = Field.high(32n,30n,w)
      +now = L.bit(Q.top_u32(s),L.scale(top,1n))
      +then = L.bit(Q.top_u32(put),L.scale(top,1n))
      Equal.trans(Nat,U32.to_nat(U32.shrn(x,30n)),high,now,Field.shrn_high(30n,x),
        Equal.trans(Nat,high,then,now,top_pair(30n,carry,w),
          Equal.cong(U32,Nat,k => L.bit(Q.top_u32(k),L.scale(top,1n)),put,s,Equal.sym(U32,s,put,eq))))

def scaled_bit(b: Bool,+cap: Nat) -> {Nat.mul(L.scale(b,1n),cap) == L.scale(b,cap) : Nat}:
  match b:
    case False{}: N.zero_mul(cap)
    case True{}: N.add_zero(cap)

def combine(+a: Nat,+b: Nat,+c: Nat,+cap: Nat,+digit: Nat,+u: Bool,+v: Bool,
    prev: {Nat.add(b,L.scale(u,cap)) == Nat.double(a) : Nat},next: {Nat.add(c,L.scale(v,cap)) == Nat.double(b) : Nat},
    pair: {digit == L.bit(v,L.scale(u,1n)) : Nat}) ->
    {Nat.add(c,Nat.mul(digit,cap)) == Math.quad(a) : Nat}:
  +x = L.scale(u,cap)
  +y = L.scale(v,cap)
  +coef = L.scale(u,1n)
  +scale : {Nat.mul(coef,cap) == x : Nat} = scaled_bit(u,cap)
  %Equal.sym(Nat,digit,L.bit(v,coef),pair) : {Nat.add(c,Nat.mul(_,cap)) == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.mul(L.bit(v,coef),cap),Nat.add(Nat.double(Nat.mul(coef,cap)),y),Q.bit_product(v,coef,cap)) : {Nat.add(c,_) == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.mul(coef,cap),x,scale) : {Nat.add(c,Nat.add(Nat.double(_),y)) == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.double(x),y),Nat.add(y,Nat.double(x)),N.add_comm(Nat.double(x),y)) : {Nat.add(c,_) == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.add(c,Nat.add(y,Nat.double(x))),Nat.add(Nat.add(c,y),Nat.double(x)),N.add_assoc_sym(c,y,Nat.double(x))) : {_ == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.add(c,y),Nat.double(b),next) : {Nat.add(_,Nat.double(x)) == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.double(b),Nat.double(x)),Nat.double(Nat.add(b,x)),Equal.sym(Nat,Nat.double(Nat.add(b,x)),Nat.add(Nat.double(b),Nat.double(x)),Math.double_add(b,x))) : {_ == Math.quad(a) : Nat}
  %Equal.sym(Nat,Nat.add(b,x),Nat.double(a),prev) : {Nat.double(_) == Math.quad(a) : Nat}
  {==}

def twice(w: F.W4,+base: Nat,+width: {L.pow2(32n) == base : Nat}) ->
    {Nat.add(Q.rank(F.W4.shl1(F.W4.shl1(w)),base),Nat.mul(Advance.digit(w),capacity(base))) == Math.quad(Q.rank(w,base)) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +before : F.W4 = F.W4{a,b,c,d}
      +after = F.W4.shl1(before)
      combine(Q.rank(before,base),Q.rank(after,base),Q.rank(F.W4.shl1(after),base),capacity(base),Advance.digit(before),
        Q.top_u32(a),Q.top_u32(Q.high_word(after)),once(before,base,width),once(after,base,width),digit_at(a,b))
