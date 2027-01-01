import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-right-bits-proof.bend as Bits
import ./restoring-word-proof.bend as Word
import ./sqrt-restoring-math-proof.bend as Math
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def or_zero(+x: U32) -> {U32.or(x,0) == x : U32}:
  Equal.trans(U32,U32.or(x,0),U32.or(0,x),x,Field.u32_or_comm(x,0),Field.u32_zero_or(x))

def low_two(+x: U32) -> {U32.shln(U32.or(U32.shln(x,1n),0),1n) == U32.shln(x,2n) : U32}:
  Equal.cong(U32,U32,k => U32.shln(k,1n),U32.or(U32.shln(x,1n),0),U32.shln(x,1n),or_zero(U32.shln(x,1n)))

def merge_low(+x: U32,+a: U32) -> {U32.to_nat(U32.or(U32.shln(x,2n),U32.shrn(a,30n))) ==
    Nat.add(U32.to_nat(U32.or(U32.shln(x,2n),0)),U32.to_nat(U32.shrn(a,30n))) : Nat}:
  +s = U32.shln(x,2n)
  +d = U32.shrn(a,30n)
  +p = Nat.mul(Bits.low(30n,x),L.pow2(2n))
  +r = U32.to_nat(U32.or(s,0))
  +h = Bits.high(30n,a)
  +q = Nat.add(p,h)
  +zf = Equal.cong(U32,Nat,U32.to_nat,U32.or(s,0),U32.or(0,s),Field.u32_or_comm(s,0))
  +rank = Equal.trans(Nat,r,U32.to_nat(U32.or(0,s)),p,zf,
    Equal.trans(Nat,U32.to_nat(U32.or(0,s)),Nat.add(p,Bits.high(30n,0)),p,Bits.join_rank(30n,2n,x,0,{==}),N.add_zero(p)))
  +merged = Equal.trans(Nat,U32.to_nat(U32.or(s,d)),U32.to_nat(U32.or(d,s)),q,
    Equal.cong(U32,Nat,U32.to_nat,U32.or(s,d),U32.or(d,s),Field.u32_or_comm(s,d)),Bits.join_rank(30n,2n,x,a,{==}))
  Equal.trans(Nat,U32.to_nat(U32.or(s,d)),q,Nat.add(r,U32.to_nat(d)),merged,
    Equal.trans(Nat,q,Nat.add(r,h),Nat.add(r,U32.to_nat(d)),
      Equal.cong(Nat,Nat,k => Nat.add(k,h),p,r,Equal.sym(Nat,r,p,rank)),
      Equal.cong(Nat,Nat,k => Nat.add(r,k),h,U32.to_nat(d),Equal.sym(Nat,U32.to_nat(d),h,Field.shrn_high(30n,a)))))

def low_at(+lo: U32,+a: U32) -> {
    U32.to_nat(U32.or(U32.shln(U32.or(U32.shln(lo,1n),0),1n),U32.shrn(a,30n))) ==
    Nat.add(U32.to_nat(U32.or(U32.shln(U32.or(U32.shln(lo,1n),0),1n),0)),U32.to_nat(U32.shrn(a,30n))) : Nat}:
  %Equal.sym(U32,U32.shln(U32.or(U32.shln(lo,1n),0),1n),U32.shln(lo,2n),low_two(lo)) :
    {U32.to_nat(U32.or(_,U32.shrn(a,30n))) == Nat.add(U32.to_nat(U32.or(_,0)),U32.to_nat(U32.shrn(a,30n))) : Nat}
  merge_low(lo,a)

def add_rank(+base: Nat,+hi: U32,+low: U32,+fresh: U32,+digit: Nat,rank: {U32.to_nat(fresh) == Nat.add(U32.to_nat(low),digit) : Nat}) ->
    {W.rank(base,F.W2{hi,fresh}) == Nat.add(W.rank(base,F.W2{hi,low}),digit) : Nat}:
  +hi_part = Nat.mul(U32.to_nat(hi),base)
  %Equal.sym(Nat,U32.to_nat(fresh),Nat.add(U32.to_nat(low),digit),rank) : {Nat.add(hi_part,_) == Nat.add(Nat.add(hi_part,U32.to_nat(low)),digit) : Nat}
  N.add_assoc_sym(hi_part,U32.to_nat(low),digit)

def inserted(+base: Nat,w: F.W2,+a: U32) ->
    {W.rank(base,F.W2.shl1(F.W2.shl1(w,0),U32.shrn(a,30n))) ==
      Nat.add(W.rank(base,F.W2.shl1(F.W2.shl1(w,0),0)),U32.to_nat(U32.shrn(a,30n))) : Nat}:
  match w:
    case F.W2{+hi,+lo}:
      +h = U32.or(U32.shln(hi,1n),U32.shrn(lo,31n))
      +l = U32.or(U32.shln(lo,1n),0)
      +h2 = U32.or(U32.shln(h,1n),U32.shrn(l,31n))
      +l2 = U32.shln(l,1n)
      +d = U32.shrn(a,30n)
      add_rank(base,h2,U32.or(l2,0),U32.or(l2,d),U32.to_nat(d),low_at(lo,a))

def twice(+base: Nat,+half: Nat,+w: F.W2,+bit: Bool,+word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    fit: N.lt(W.rank(base,w),Nat.mul(half,base)),room: N.lt(W.rank(base,F.W2.shl1(w,0)),Nat.mul(half,base))) ->
    {W.rank(base,F.W2.shl1(F.W2.shl1(w,0),F.u01(bit))) == L.bit(bit,Nat.double(W.rank(base,w))) : Nat}:
  +shift = F.W2.shl1(w,0)
  +rank = W.rank(base,shift)
  +out = W.rank(base,F.W2.shl1(shift,F.u01(bit)))
  +r = W.rank(base,w)
  Equal.trans(Nat,out,L.bit(bit,rank),L.bit(bit,Nat.double(r)),Word.shift(shift,bit,base,half,word,halfword,room),
    Equal.cong(Nat,Nat,k => L.bit(bit,k),rank,Nat.double(r),Word.shift(w,False{},base,half,word,halfword,fit)))

def pair(+base: Nat,+half: Nat,+w: F.W2,+a: U32,word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},
    fit: N.lt(W.rank(base,w),Nat.mul(half,base)),room: N.lt(W.rank(base,F.W2.shl1(w,0)),Nat.mul(half,base))) ->
    {W.rank(base,F.W2.shl1(F.W2.shl1(w,0),U32.shrn(a,30n))) == Math.append(W.rank(base,w),U32.to_nat(U32.shrn(a,30n))) : Nat}:
  +r = W.rank(base,w)
  +d = U32.to_nat(U32.shrn(a,30n))
  +shift = F.W2.shl1(w,0)
  +rank = W.rank(base,F.W2.shl1(shift,0))
  Equal.trans(Nat,W.rank(base,F.W2.shl1(shift,U32.shrn(a,30n))),Nat.add(rank,d),Math.append(r,d),inserted(base,w,a),
    Equal.cong(Nat,Nat,k => Nat.add(k,d),rank,Math.quad(r),twice(base,half,w,False{},word,halfword,fit,room)))
