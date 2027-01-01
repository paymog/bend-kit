import Base
import ./f64.bend as F
import ./round-unit-shift-proof.bend as A
import ./round-unit-value-proof.bend as U
import ./round-wide-add-proof.bend as W
import ./round-increment-proof.bend as I
import ../bits/field-proof.bend as B
import ./round-clz-proof.bend as C
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/lemmas.bend as Local
import bend-mathlib@0.8.0.0/nat.bend as N

def sum(+a: U32, +b: U32, +d: Nat) -> F.W4:
  F.W4.add(F.W4{a,b,0,0},A.aligned(Nat.is_lt(d,21n),d))

def room(+a: Nat, +b: Nat, +m: Nat, +v: Nat, +base: Nat, ah: N.lt(a,m), bh: N.le(b,m),
    bound: {v == Nat.add(m,m) : Nat}, h: N.lt(v,base)) -> N.lt(Nat.add(Nat.add(a,b),1n),base):
  +total = Nat.add(a,b)
  +ab = N.lt_of_lt_of_le(total,Nat.add(m,b),Nat.add(m,m),N.add_lt_add_right(a,m,b,ah),N.add_le_add_left(b,m,m,bh))
  +e = N.add_comm(total,1n)
  +le = N.succ_le_of_lt(total,Nat.add(m,m),ab)
  +lt = N.lt_of_le_of_lt(1n+total,Nat.add(m,m),base,le,L.lt_rw(Nat.add(m,m),v,base,Equal.sym(Nat,v,Nat.add(m,m),bound),h))
  L.lt_rw(Nat.add(total,1n),1n+total,base,e,lt)

def allow(+a: Nat, +b: Nat, +k: Nat, +j: Nat, +p: Nat, ah: N.lt(a,L.pow2(k)), bh: N.le(b,L.pow2(j)),
    h: N.le(j,k), lim: N.lt(1n+k,p)) -> N.lt(Nat.add(Nat.add(a,b),1n),L.pow2(p)):
  room(a,b,L.pow2(k),L.pow2(1n+k),L.pow2(p),ah,N.le_trans(b,L.pow2(j),L.pow2(k),bh,C.pow_le(j,k,h)),
    Equal.sym(Nat,Nat.add(L.pow2(k),L.pow2(k)),L.pow2(1n+k),N.double_eq_add_sym(L.pow2(k))),B.pow2_lt(1n+k,p,lim))

def room_top(+a: Nat, +b: Nat, ah: N.lt(a,L.pow2(21n)), bh: N.le(b,L.pow2(20n))) -> N.lt(Nat.add(Nat.add(a,b),1n),L.pow2(32n)):
  allow(a,b,21n,20n,32n,ah,bh,{==},{==})

def retained_at(+a: U32, +b: U32, +w: F.W4, eq: W.Retained(w)) -> W.Retained(F.W4.add(F.W4{a,b,0,0},w)):
  %Equal.sym(F.W4,w,F.W4{W.high(w),W.low(w),0,0},eq) : W.Retained(F.W4.add(F.W4{a,b,0,0},_))
  W.retained(a,b,W.high(w),W.low(w))

def value_at(+a: U32, +b: U32, +w: F.W4, +p: U32, +q: U32, +base: Nat, +u: Nat,
    eq: {w == F.W4{p,q,0,0} : F.W4}, h: {W.upper_value(base,w) == u : Nat},
    add: {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) == Nat.add(I.decode(base,F.W2{a,b}),I.decode(base,F.W2{p,q})) : Nat}) ->
    {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},w)) == Nat.add(I.decode(base,F.W2{a,b}),u) : Nat}:
  +er = Equal.sym(F.W4,w,F.W4{p,q,0,0},eq)
  %er : {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},_)) == Nat.add(I.decode(base,F.W2{a,b}),u) : Nat}
  %h : {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) == Nat.add(I.decode(base,F.W2{a,b}),_) : Nat}
  %er : {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) == Nat.add(I.decode(base,F.W2{a,b}),W.upper_value(base,_)) : Nat}
  add

# Both package paths name the same powers. Rewrite without expanding 2^32 (bendlang/bend#1071).
def power_agrees(n: Nat) -> {L.pow2(n) == Local.pow2(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      Equal.cong(Nat,Nat,Nat.double,L.pow2(k),Local.pow2(k),power_agrees(k))

def projected_at(+a: U32, +b: U32, +p: U32, +q: U32, +base: Nat,
    +eq: {base == Local.pow2(32n) : Nat}, h: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(p)),1n),base)) ->
    {W.upper_value(base,F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) ==
      Nat.add(I.decode(base,F.W2{a,b}),I.decode(base,F.W2{p,q})) : Nat}:
  %Equal.sym(Nat,base,Local.pow2(32n),eq) :
    {W.upper_value(_,F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) == Nat.add(I.decode(_,F.W2{a,b}),I.decode(_,F.W2{p,q})) : Nat}
  W.exact(a,b,p,q,(%eq : N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(p)),1n),_); h))

def projected(+a: U32, +b: U32, +p: U32, +q: U32,
    h: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(p)),1n),L.pow2(32n))) ->
    {W.upper_value(L.pow2(32n),F.W4.add(F.W4{a,b,0,0},F.W4{p,q,0,0})) ==
      Nat.add(I.decode(L.pow2(32n),F.W2{a,b}),I.decode(L.pow2(32n),F.W2{p,q})) : Nat}:
  projected_at(a,b,p,q,L.pow2(32n),power_agrees(32n),h)

def exact_at(+a: U32, +b: U32, +w: F.W4, +p: U32, +q: U32, +u: Nat,
    ew: {w == F.W4{p,q,0,0} : F.W4}, ev: {W.upper_value(L.pow2(32n),w) == u : Nat},
    room: N.lt(Nat.add(Nat.add(U32.to_nat(a),U32.to_nat(p)),1n),L.pow2(32n))) ->
    {W.upper_value(L.pow2(32n),F.W4.add(F.W4{a,b,0,0},w)) == Nat.add(I.decode(L.pow2(32n),F.W2{a,b}),u) : Nat}:
  value_at(a,b,w,p,q,L.pow2(32n),u,ew,ev,projected(a,b,p,q,room))

def exact(+a: U32, +b: U32, +d: Nat, h: N.lt(U32.to_nat(a),L.pow2(21n))) ->
    {W.upper_value(L.pow2(32n),F.W4.add(F.W4{a,b,0,0},A.aligned(Nat.is_lt(d,21n),d))) ==
      Nat.add(I.decode(L.pow2(32n),F.W2{a,b}),L.pow2(Nat.sub(52n,d))) : Nat}:
  +s = Nat.is_lt(d,21n)
  +w = A.aligned(s,d)
  exact_at(a,b,w,W.high(w),W.low(w),L.pow2(Nat.sub(52n,d)),U.retained(s,d),U.value(d),
    room_top(U32.to_nat(a),U32.to_nat(W.high(w)),h,U.high_bound(s,d)))
