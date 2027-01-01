import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-small-shift-proof.bend as Small
import ./decimal-reader-left-proof.bend as Left
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel_high(+a: Nat,+stride: Nat,+r: Nat,+factor: Nat,+cap: Nat,
    fit: N.lt(Nat.mul(Nat.add(Nat.mul(a,stride),r),factor),Nat.mul(cap,stride))) -> N.lt(Nat.mul(a,factor),cap):
  +p = Nat.mul(a,stride)
  +q = Nat.mul(p,factor)
  +t = Nat.mul(Nat.add(p,r),factor)
  +w = Nat.mul(Nat.mul(a,factor),stride)
  +bound = Nat.mul(cap,stride)
  N.lt_of_mul_lt_mul_right(Nat.mul(a,factor),cap,stride,
    (%Big.product_order(a,stride,factor) : N.lt(_,bound);
     N.lt_of_le_of_lt(q,t,bound,N.mul_le_mul_right(p,Nat.add(p,r),factor,N.le_add_right(p,r)),fit)))

def top_room(+base: Nat,+cap: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+factor: Nat,
    fit: N.lt(Nat.mul(W.rank(F.W4{a,b,c,d},base),factor),Nat.mul(cap,Nat.mul(Nat.mul(base,base),base)))) ->
    N.lt(Nat.mul(U32.to_nat(a),factor),cap):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(c)
  +w = U32.to_nat(d)
  +r = W.push(base,W.push(base,y,z),w)
  +s = Nat.mul(Nat.mul(base,base),base)
  cancel_high(x,s,r,factor,cap,
    (%Large.group_three(base,x,y,z,w) : N.lt(Nat.mul(_,factor),Nat.mul(cap,s)); fit))

def spare(+a: U32,+j: Nat,+k: Nat,+n: Nat,+base: Nat,
    span: {Nat.add(j,k) == n : Nat},word: {L.pow2(n) == base : Nat},fit: N.lt(Nat.mul(U32.to_nat(a),L.pow2(k)),base)) ->
    {Field.high(32n,j,Field.word(a)) == 0n : Nat}:
  +p = L.pow2(j)
  +q = L.pow2(k)
  +s = Nat.add(j,k)
  +pow = Equal.trans(Nat,Nat.mul(p,q),L.pow2(s),base,Equal.sym(Nat,L.pow2(s),Nat.mul(p,q),Field.pow2_add(j,k)),
    Equal.trans(Nat,L.pow2(s),L.pow2(n),base,Equal.cong(Nat,Nat,L.pow2,s,n,span),word))
  Left.room_at(a,j,N.lt_of_mul_lt_mul_right(U32.to_nat(a),p,q,(%Equal.sym(Nat,Nat.mul(p,q),base,pow) : N.lt(Nat.mul(U32.to_nat(a),q),_); fit)))

def bits(+base: Nat,+k: U32,+a: U32,+b: U32,+c: U32,+d: U32,+word: {L.pow2(32n) == base : Nat},+size: N.lt(U32.to_nat(k),32n),
    fit: N.lt(Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k))),Nat.mul(base,Nat.mul(Nat.mul(base,base),base)))) ->
    {W.rank(F.W4.shl(F.W4{a,b,c,d},k),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  +n = U32.to_nat(k)
  +j = U32.to_nat(U32.sub(32,k))
  +room = spare(a,j,n,32n,base,Small.complement(k,size),word,top_room(base,base,a,b,c,d,L.pow2(n),fit))
  Left.bit_case(U32.is_zero(k),k,base,a,b,c,d,size,{==},word,room)

def bits_only(+base: Nat,+k: U32,w: F.W4,+word: {L.pow2(32n) == base : Nat},+size: N.lt(U32.to_nat(k),32n),
    fit: N.lt(Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))),Nat.mul(base,Nat.mul(Nat.mul(base,base),base)))) ->
    {W.rank(F.W4.shl.bits(k,w),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +x : F.W4 = F.W4{a,b,c,d}
      %Small.small_left(k,x,size) : {W.rank(_,base) == Nat.mul(W.rank(x,base),L.pow2(U32.to_nat(k))) : Nat}
      bits(base,k,a,b,c,d,word,size,fit)
