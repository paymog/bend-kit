import Base
import ./div-left-grid-proof.bend as Grid
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-reader-left-proof.bend as Shift
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-cache-product-interval-proof.bend as Weak
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift_cap(large: Bool,+n: Nat,+k: Nat,+z: Nat,+limit: Nat,+low: Nat,
    +test: {Nat.is_lt(k,54n) == large : Bool},+placed: {z == Nat.mul(n,L.pow2(k)) : Nat},
    hi: N.lt(z,limit),lo: N.le(low,n),edge: {Nat.mul(low,L.pow2(54n)) == limit : Nat}) -> N.lt(k,54n):
  match large:
    case True{}: test
    case False{}:
      +f = L.pow2(k)
      +g = L.pow2(54n)
      +p = Nat.mul(low,g)
      +m = Nat.mul(low,f)
      +v = Nat.mul(n,f)
      +pow = Shift.power_le(Nat.is_lt(54n,k),54n,k,{==},N.le_of_not_lt(k,54n,test))
      +a = N.mul_le_mul_left(g,f,low,pow)
      +b = N.mul_le_mul_right(low,n,f,lo)
      +c = N.le_trans(p,m,v,a,b)
      +d = Weak.le_left_at(limit,p,v,Equal.sym(Nat,p,limit,edge),c)
      +bad = N.lt_of_le_of_lt(limit,z,limit,Weak.le_right_at(limit,v,z,Equal.sym(Nat,z,v,placed),d),hi)
      Empty.absurd(N.lt(k,54n),N.lt_irrefl(limit)(bad))

def exact(+n: Nat,+z: Nat,+k: Nat,+lim: Nat,+half: Nat,
    lo: N.le(L.pow2(63n),n),hi: N.lt(z,lim),placed: {z == Nat.mul(n,L.pow2(k)) : Nat},cap: {L.pow2(117n) == lim : Nat},
    shape: {L.pow2(63n) == half : Nat}) ->
    &g: Nat -> N.lt(0n,L.pow2(g)) & {Nat.add(g,k) == 63n : Nat} & {Nat.mul(L.pow2(g),L.pow2(k)) == half : Nat}:
  +p = Nat.mul(L.pow2(63n),L.pow2(54n))
  +edge = Equal.trans(Nat,p,L.pow2(117n),lim,Pow.split_power(63n,54n,117n,{==}),cap)
  +bound = shift_cap(Nat.is_lt(k,54n),n,k,z,lim,L.pow2(63n),{==},placed,hi,lo,edge)
  +small = N.le_trans(k,54n,63n,N.le_of_lt(k,54n,bound),{==})
  +g = Nat.sub(63n,k)
  +eq = N.sub_add_cancel(63n,k,small)
  (g,Field.pow2_pos(g),eq,Grid.factor(k,g,half,eq,shape))
