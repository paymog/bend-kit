import Base
import ./f64.bend as F
import ./round-remainder-proof.bend as R
import ./trunc-proof.bend as T
import ./round-normal-proof.bend as P
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower_digits(test: Bool, +a: Nat, +b: Nat, +m: Nat, +minimum: Nat,
    at_least: N.le(Nat.mul(minimum,m),R.value(m,a,b)), hb: N.lt(b,m), et: {Nat.is_lt(a,minimum) == test : Bool}) -> N.le(minimum,a):
  match test:
    case False{}:
      N.le_of_not_lt(a,minimum,et)
    case True{}:
      +p = Nat.mul(minimum,m)
      +v = R.value(m,a,b)
      Empty.absurd(N.le(minimum,a),N.lt_irrefl(p)(N.lt_of_le_of_lt(p,v,p,at_least,R.rem_lt(m,a,b,minimum,et,hb))))

def upper_digits(test: Bool, +a: Nat, +b: Nat, +m: Nat, +maximum: Nat,
    below: N.lt(R.value(m,a,b),Nat.mul(maximum,m)), et: {Nat.is_lt(a,maximum) == test : Bool}) -> N.lt(a,maximum):
  match test:
    case True{}:
      et
    case False{}:
      +p = Nat.mul(maximum,m)
      +q = Nat.mul(a,m)
      +v = R.value(m,a,b)
      +le = N.le_trans(p,q,v,N.mul_le_mul_right(maximum,a,m,N.le_of_not_lt(a,maximum,et)),N.le_add_right(q,b))
      Empty.absurd(N.lt(a,maximum),N.lt_irrefl(p)(N.lt_of_le_of_lt(p,v,p,le,below)))

def exact_edge(+a: Nat, +b: Nat, +m: Nat, +top: Nat, +pos: N.lt(0n,m), +hb: N.lt(b,m),
    e: {R.value(m,a,b) == Nat.mul(top,m) : Nat}) -> {a == top : Nat} & {b == 0n : Nat}:
  +v = R.value(m,a,b)
  +p = Nat.mul(top,m)
  +alt : {Nat.add(Nat.mul(top,m),0n) == v : Nat} =
    Equal.trans(Nat,Nat.add(p,0n),p,v,N.add_zero(p),Equal.sym(Nat,v,p,e))
  (Equal.trans(Nat,a,Nat.div(v,m),top,L.div_unique(m,a,b,v,pos,hb,{==}),
    Equal.sym(Nat,top,Nat.div(v,m),L.div_unique(m,top,0n,v,pos,pos,alt))),
   Equal.trans(Nat,b,Nat.mod(v,m),0n,L.mod_unique(a,b,v,m,hb,{==}),
    Equal.sym(Nat,0n,Nat.mod(v,m),L.mod_unique(top,0n,v,m,pos,alt))))

def pack_edge(+a: U32, +b: U32, +limit_hi: Nat, eh: {U32.to_nat(2097152) == limit_hi : Nat},
    proofs: {U32.to_nat(a) == limit_hi : Nat} & {U32.to_nat(b) == 0n : Nat}) -> {F.W4{a,b,0,0} == F.W4{2097152,0,0,0} : F.W4}:
  (hi,lo) = proofs
  %Equal.sym(U32,a,2097152,L.u32_to_nat_inj(a,2097152,Equal.trans(Nat,U32.to_nat(a),limit_hi,U32.to_nat(2097152),hi,Equal.sym(Nat,U32.to_nat(2097152),limit_hi,eh)))) :
    {F.W4{_,b,0,0} == F.W4{2097152,0,0,0} : F.W4}
  Equal.cong(U32,F.W4,v => F.W4{2097152,v,0,0},b,0,L.u32_to_nat_inj(b,0,lo))

def carry_value(+a: U32, +b: U32, +m: Nat, +limit_hi: Nat,
    pos: N.lt(0n,m), hb: N.lt(U32.to_nat(b),m), eh: {U32.to_nat(2097152) == limit_hi : Nat},
    e: {R.value(m,U32.to_nat(a),U32.to_nat(b)) == Nat.mul(limit_hi,m) : Nat}) -> {F.W4{a,b,0,0} == F.W4{2097152,0,0,0} : F.W4}:
  pack_edge(a,b,limit_hi,eh,exact_edge(U32.to_nat(a),U32.to_nat(b),m,limit_hi,pos,hb,e))
