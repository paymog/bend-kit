import Base
import ./f64.bend as F
import ./round-unit-shift-proof.bend as A
import ./round-wide-add-proof.bend as V
import ./round-clz-proof.bend as C
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def sub_before_add(+x: Nat, y: Nat, +z: Nat, h: N.le(y,x)) -> {Nat.add(Nat.sub(x,y),z) == Nat.sub(Nat.add(x,z),y) : Nat}:
  match x y:
    case 0n 0n:
      Equal.sym(Nat,Nat.sub(z,0n),z,N.sub_zero(z))
    case 1n+ +p 0n:
      +n : Nat = 1n+p
      +t = Nat.add(n,z)
      %Equal.sym(Nat,Nat.sub(n,0n),n,N.sub_zero(n)) : {Nat.add(_,z) == Nat.sub(t,0n) : Nat}
      Equal.sym(Nat,Nat.sub(t,0n),t,N.sub_zero(t))
    case 0n 1n+q:
      Empty.absurd({Nat.add(Nat.sub(0n,1n+q),z) == Nat.sub(Nat.add(0n,z),1n+q) : Nat},T.false_true(h))
    case 1n+p 1n+q:
      sub_before_add(p,q,z,h)

def high_limb(+k: Nat, +n: Nat, +r: Nat, +m: Nat, eh: {U32.to_nat(U32.shln(1,k)) == L.pow2(k) : Nat},
    em: {m == L.pow2(n) : Nat}, er: {Nat.add(k,n) == r : Nat}) ->
    {V.upper_value(m,F.W4{U32.shln(1,k),0,0,0}) == L.pow2(r) : Nat}:
  %Equal.sym(Nat,m,L.pow2(n),em) : {Nat.add(Nat.mul(U32.to_nat(U32.shln(1,k)),_),0n) == L.pow2(r) : Nat}
  %er : {Nat.add(Nat.mul(U32.to_nat(U32.shln(1,k)),L.pow2(n)),0n) == L.pow2(_) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.shln(1,k)),L.pow2(k),eh) : {Nat.add(Nat.mul(_,L.pow2(n)),0n) == L.pow2(Nat.add(k,n)) : Nat}
  Equal.trans(Nat,Nat.add(Nat.mul(L.pow2(k),L.pow2(n)),0n),Nat.mul(L.pow2(k),L.pow2(n)),L.pow2(Nat.add(k,n)),
    N.add_zero(Nat.mul(L.pow2(k),L.pow2(n))),Equal.sym(Nat,L.pow2(Nat.add(k,n)),Nat.mul(L.pow2(k),L.pow2(n)),W.pow2_add(k,n)))

def small_k(+k: Nat, h: N.le(k,20n)) -> N.lt(k,32n):
  N.lt_of_le_of_lt(k,20n,32n,h,{==})

def lower_k(+d: Nat, h: N.le(21n,d)) -> N.lt(Nat.sub(52n,d),32n):
  N.lt_of_le_of_lt(Nat.sub(52n,d),31n,32n,N.sub_le_sub_left(21n,d,h,52n),{==})

def low_limb(+m: Nat, +k: Nat, h: N.lt(k,32n)) ->
    {V.upper_value(m,F.W4{0,U32.shln(1,k),0,0}) == L.pow2(k) : Nat}:
  W.shln_one_nat(k,h)

def high_equation(+d: Nat, h: N.le(d,20n)) -> {Nat.add(Nat.sub(20n,d),32n) == Nat.sub(52n,d) : Nat}:
  sub_before_add(20n,d,32n,h)

def shift_value(+k: Nat, h: N.lt(k,32n)) ->
    {U32.to_nat(U32.shln(1,k)) == L.pow2(k) : Nat}:
  W.shln_one_nat(k,h)

def hi_case(+d: Nat, +base: Nat, eb: {base == L.pow2(32n) : Nat}, h: N.le(d,20n)) ->
    {V.upper_value(base,F.W4{U32.shln(1,Nat.sub(20n,d)),0,0,0}) == L.pow2(Nat.sub(52n,d)) : Nat}:
  +k = Nat.sub(20n,d)
  high_limb(k,32n,Nat.sub(52n,d),base,shift_value(k,small_k(k,N.sub_le(20n,d))),eb,high_equation(d,h))

def value_case(s: Bool, +d: Nat, +base: Nat, eb: {base == L.pow2(32n) : Nat}, test: {Nat.is_lt(d,21n) == s : Bool}) ->
    {V.upper_value(base,A.aligned(s,d)) == L.pow2(Nat.sub(52n,d)) : Nat}:
  match s:
    case True{}:
      hi_case(d,base,eb,N.le_of_lt_succ(d,20n,test))
    case False{}:
      low_limb(base,Nat.sub(52n,d),lower_k(d,N.le_of_not_lt(d,21n,test)))

def value(+d: Nat) -> {V.upper_value(L.pow2(32n),A.aligned(Nat.is_lt(d,21n),d)) == L.pow2(Nat.sub(52n,d)) : Nat}:
  value_case(Nat.is_lt(d,21n),d,L.pow2(32n),{==},{==})

def shifted_bound(+k: Nat, +n: Nat, +h: N.le(k,n), p: {U32.to_nat(U32.shln(1,k)) == L.pow2(k) : Nat}) ->
    N.le(U32.to_nat(U32.shln(1,k)),L.pow2(n)):
  %Equal.sym(Nat,U32.to_nat(U32.shln(1,k)),L.pow2(k),p) : N.le(_,L.pow2(n))
  C.pow_le(k,n,h)

def high_bound_at(s: Bool, +d: Nat, +n: Nat, h20: N.le(20n,n)) -> N.le(U32.to_nat(V.high(A.aligned(s,d))),L.pow2(n)):
  match s:
    case False{}: N.zero_le(L.pow2(n))
    case True{}:
      +k = Nat.sub(20n,d)
      +h = N.le_trans(k,20n,n,N.sub_le(20n,d),h20)
      shifted_bound(k,n,h,shift_value(k,small_k(k,N.sub_le(20n,d))))

def high_bound(s: Bool, +d: Nat) -> N.le(U32.to_nat(V.high(A.aligned(s,d))),L.pow2(20n)):
  high_bound_at(s,d,20n,{==})

def retained(s: Bool, +d: Nat) -> V.Retained(A.aligned(s,d)):
  match s:
    case True{}: {==}
    case False{}: {==}
