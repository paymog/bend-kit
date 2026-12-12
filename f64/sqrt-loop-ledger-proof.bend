import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as Q
import ./sqrt-advance-proof.bend as Advance
import ./sqrt-restoring-math-proof.bend as Math
import ./sqrt-stream-shift-proof.bend as Stream
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(n: Nat,+x: Nat) -> Nat:
  match n:
    case 0n: x
    case 1n+k: scaled(k,Math.quad(x))

def le_double(+bound: Nat) -> N.le(bound,Nat.double(bound)):
  %Equal.sym(Nat,Nat.double(bound),Nat.add(bound,bound),N.double_eq_add(bound)) : N.le(bound,_)
  N.le_add_right(bound,bound)

def width(n: Nat,+x: Nat) -> Nat:
  match n:
    case 0n: x
    case 1n+k: width(k,Nat.double(x))

def le_width(n: Nat,+x: Nat) -> N.le(x,width(n,x)):
  match n:
    case 0n: N.le_refl(x)
    case 1n+ +k:
      +d = Nat.double(x)
      N.le_trans(x,d,width(k,d),le_double(x),le_width(k,d))

def digit_lt(w: F.W4) -> N.lt(Advance.digit(w),4n):
  match w:
    case F.W4{a,b,c,d}: Advance.digit_fit(a)

def next_fit(+prefix: Nat,+bound: Nat,+digit: Nat,prior: N.lt(prefix,Math.square(bound)),bits: N.lt(digit,4n)) ->
    N.lt(Math.append(prefix,digit),Math.square(Nat.double(bound))):
  +a = Math.quad(prefix)
  +b = Math.quad(1n+prefix)
  +c = Math.quad(Math.square(bound))
  +goal = Math.square(Nat.double(bound))
  +dec = N.add_lt_add_left(digit,4n,a,bits)
  +next : N.lt(Math.append(prefix,digit),b) =
    (%Equal.sym(Nat,b,Nat.add(a,4n),N.add_comm(4n,a)) : N.lt(Math.append(prefix,digit),_); dec)
  +fit = Math.quad_le(1n+prefix,Math.square(bound),N.succ_le_of_lt(prefix,Math.square(bound),prior))
  %Equal.sym(Nat,goal,c,Math.square_double(bound)) : N.lt(Math.append(prefix,digit),_)
  N.lt_of_lt_of_le(Math.append(prefix,digit),b,c,next,fit)

def quad_mul(+a: Nat,+b: Nat) -> {Nat.mul(Math.quad(a),b) == Math.quad(Nat.mul(a,b)) : Nat}:
  +x = Nat.mul(Nat.double(a),b)
  +y = Nat.double(Nat.mul(a,b))
  Equal.trans(Nat,Nat.mul(Math.quad(a),b),Nat.double(x),Nat.double(y),Q.double_mul(Nat.double(a),b),
    Equal.cong(Nat,Nat,Nat.double,x,y,Q.double_mul(a,b)))

def step_at(+prefix: Nat,+digit: Nat,+large: Nat,+old: Nat,+new: Nat,
    spill: {Nat.add(new,Nat.mul(digit,large)) == Math.quad(old) : Nat}) ->
    {Q.push(large,Math.append(prefix,digit),new) == Math.quad(Q.push(large,prefix,old)) : Nat}:
  +p = Math.quad(prefix)
  +base = Nat.mul(p,large)
  +d = Nat.mul(digit,large)
  +total = Math.quad(Q.push(large,prefix,old))
  %Equal.sym(Nat,Nat.mul(Nat.add(p,digit),large),Nat.add(base,d),N.add_mul(p,digit,large)) : {Nat.add(_,new) == total : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(base,d),new),Nat.add(base,Nat.add(d,new)),N.add_assoc(base,d,new)) : {_ == total : Nat}
  %Equal.sym(Nat,Nat.add(d,new),Nat.add(new,d),N.add_comm(d,new)) : {Nat.add(base,_) == total : Nat}
  %Equal.sym(Nat,Nat.add(new,d),Math.quad(old),spill) : {Nat.add(base,_) == total : Nat}
  %Equal.sym(Nat,base,Math.quad(Nat.mul(prefix,large)),quad_mul(prefix,large)) : {Nat.add(_,Math.quad(old)) == total : Nat}
  Equal.sym(Nat,total,Nat.add(Math.quad(Nat.mul(prefix,large)),Math.quad(old)),Math.quad_add(Nat.mul(prefix,large),old))

def tail(+w: F.W4) -> F.W4: F.W4.shl1(F.W4.shl1(w))

def total(+base: Nat,+prefix: Nat,+w: F.W4) -> Nat: Q.push(Stream.capacity(base),prefix,Q.rank(w,base))

def step(+base: Nat,+prefix: Nat,+w: F.W4,word: {L.pow2(32n) == base : Nat}) ->
    {total(base,Math.append(prefix,Advance.digit(w)),tail(w)) == Math.quad(total(base,prefix,w)) : Nat}:
  step_at(prefix,Advance.digit(w),Stream.capacity(base),Q.rank(w,base),Q.rank(tail(w),base),Stream.twice(w,base,word))
