import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-whole-shift-proof.bend as Whole
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def leading_zero(+a: U32,+stride: Nat,+tail: Nat,fit: N.lt(W.push(stride,U32.to_nat(a),tail),stride)) -> {a == 0 : U32}:
  +v = U32.to_nat(a)
  +p = Nat.mul(v,stride)
  +q = W.push(stride,v,tail)
  +h = N.lt_of_le_of_lt(p,q,stride,N.le_add_right(p,tail),fit)
  +s = Nat.mul(1n,stride)
  +one : N.lt(p,s) = (%Equal.sym(Nat,s,stride,N.one_mul(stride)) : N.lt(p,_); h)
  +z = N.le_zero_eq(v,N.le_of_lt_succ(v,0n,N.lt_of_mul_lt_mul_right(v,1n,stride,one)))
  L.u32_to_nat_inj(a,0,z)

def one(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    fit: N.lt(W.rank(F.W4{a,b,c,d},base),Nat.mul(Nat.mul(base,base),base))) -> {a == 0 : U32}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(c)
  +w = U32.to_nat(d)
  +tail = W.push(base,W.push(base,y,z),w)
  +span = Nat.mul(Nat.mul(base,base),base)
  leading_zero(a,span,tail,(%Large.group_three(base,x,y,z,w) : N.lt(_,span); fit))

def two(+base: Nat,+b: U32,+c: U32,+d: U32,fit: N.lt(W.rank(F.W4{0,b,c,d},base),Nat.mul(base,base))) -> {b == 0 : U32}:
  +x = U32.to_nat(b)
  +y = U32.to_nat(c)
  +z = U32.to_nat(d)
  +tail = W.push(base,y,z)
  +span = Nat.mul(base,base)
  +v = W.push(base,W.push(base,x,y),z)
  +p : N.lt(v,span) = (%Equal.sym(Nat,W.rank(F.W4{0,b,c,d},base),v,Whole.rank3(base,b,c,d)) : N.lt(_,span); fit)
  leading_zero(b,span,tail,(%Whole.group_two(base,x,y,z) : N.lt(_,span); p))

def three(+base: Nat,+c: U32,+d: U32,fit: N.lt(W.rank(F.W4{0,0,c,d},base),base)) -> {c == 0 : U32}:
  +v = W.push(base,U32.to_nat(c),U32.to_nat(d))
  leading_zero(c,base,U32.to_nat(d),(%Whole.rank2(base,c,d) : N.lt(_,base); fit))
