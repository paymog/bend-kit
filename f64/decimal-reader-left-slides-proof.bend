import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import bend-mathlib@0.8.0.0/nat.bend as N

def push0(+base: Nat,+x: Nat) -> {W.push(base,x,0n) == Nat.mul(x,base) : Nat}:
  N.add_zero(Nat.mul(x,base))

def push2(+base: Nat,+x: Nat) -> {W.push(base,W.push(base,x,0n),0n) == Nat.mul(x,Nat.mul(base,base)) : Nat}:
  +a = W.push(base,x,0n)
  +b = Nat.mul(x,base)
  +c = Nat.mul(a,base)
  +d = Nat.mul(b,base)
  Equal.trans(Nat,W.push(base,a,0n),c,Nat.mul(x,Nat.mul(base,base)),push0(base,a),
    Equal.trans(Nat,c,d,Nat.mul(x,Nat.mul(base,base)),Equal.cong(Nat,Nat,y => Nat.mul(y,base),a,b,push0(base,x)),N.mul_assoc(x,base,base)))

def push3(+base: Nat,+x: Nat) ->
    {W.push(base,W.push(base,W.push(base,x,0n),0n),0n) == Nat.mul(x,Nat.mul(Nat.mul(base,base),base)) : Nat}:
  +a = W.push(base,W.push(base,x,0n),0n)
  +b = Nat.mul(x,Nat.mul(base,base))
  +c = Nat.mul(a,base)
  +d = Nat.mul(b,base)
  Equal.trans(Nat,W.push(base,a,0n),c,Nat.mul(x,Nat.mul(Nat.mul(base,base),base)),push0(base,a),
    Equal.trans(Nat,c,d,Nat.mul(x,Nat.mul(Nat.mul(base,base),base)),Equal.cong(Nat,Nat,y => Nat.mul(y,base),a,b,push2(base,x)),N.mul_assoc(x,Nat.mul(base,base),base)))

def two(+base: Nat,+c: U32,+d: U32) ->
    {W.rank(F.W4.slide2(F.W4{0,0,c,d}),base) == Nat.mul(W.rank(F.W4{0,0,c,d},base),Nat.mul(base,base)) : Nat}:
  +x = W.push(base,U32.to_nat(c),U32.to_nat(d))
  +v = W.rank(F.W4{0,0,c,d},base)
  +scale = Nat.mul(base,base)
  Equal.trans(Nat,W.rank(F.W4{c,d,0,0},base),Nat.mul(x,scale),Nat.mul(v,scale),push2(base,x),
    Equal.cong(Nat,Nat,y => Nat.mul(y,scale),x,v,Equal.sym(Nat,v,x,Whole.rank2(base,c,d))))

def three(+base: Nat,+d: U32) ->
    {W.rank(F.W4.slide3(F.W4{0,0,0,d}),base) == Nat.mul(W.rank(F.W4{0,0,0,d},base),Nat.mul(Nat.mul(base,base),base)) : Nat}:
  +x = U32.to_nat(d)
  +p = W.rank(F.W4{0,0,0,d},base)
  +v = Nat.mul(Nat.mul(base,base),base)
  Equal.trans(Nat,W.rank(F.W4{d,0,0,0},base),Nat.mul(x,v),Nat.mul(p,v),push3(base,x),
    Equal.cong(Nat,Nat,y => Nat.mul(y,v),x,p,Equal.sym(Nat,p,x,Whole.rank1(base,d))))
