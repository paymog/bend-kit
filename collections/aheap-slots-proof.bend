import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M

def same(-T: Data, +s: T, xs: List<&2, T>, i: Nat, +x: T) -> {M.at(T, s, M.write(T, s, i, xs, x), i) == x : T}:
  match xs i:
    case Nil{} 0n:
      {==}
    case Con{a, t} 0n:
      {==}
    case Nil{} 1n+p:
      same(T, s, Nil{}, p, x)
    case Con{a, t} 1n+p:
      same(T, s, t, p, x)

def other(-T: Data, +s: T, +xs: List<&2, T>, i: Nat, j: Nat, +x: T, diff: {Nat.is_eq(i, j) == False{} : Bool}) ->
    {M.at(T, s, M.write(T, s, i, xs, x), j) == M.at(T, s, xs, j) : T}:
  match xs i j:
    case Nil{} 0n 0n:
      Empty.absurd({x == s : T}, N.lt_zero(0n)(Equal.sym(Bool, True{}, False{}, diff)))
    case Con{a, t} 0n 0n:
      Empty.absurd({x == a : T}, N.lt_zero(0n)(Equal.sym(Bool, True{}, False{}, diff)))
    case Nil{} 0n 1n+p:
      {==}
    case Con{a, t} 0n 1n+p:
      {==}
    case Nil{} 1n+p 0n:
      {==}
    case Con{a, t} 1n+p 0n:
      {==}
    case Nil{} 1n+p 1n+q:
      other(T, s, Nil{}, p, q, x, diff)
    case Con{a, t} 1n+p 1n+q:
      other(T, s, t, p, q, x, diff)

def neq.lt(i: Nat, j: Nat, h: N.lt(i, j)) -> {Nat.is_eq(i, j) == False{} : Bool}:
  match i j:
    case 0n 0n:
      Empty.absurd({True{} == False{} : Bool}, N.lt_zero(0n)(h))
    case 0n 1n+p:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      neq.lt(p, q, h)

def neq.gt(+i: Nat, +j: Nat, h: N.lt(j, i)) -> {Nat.is_eq(i, j) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(i, j), Nat.is_eq(j, i), False{}, N.is_eq_comm(i, j), neq.lt(j, i, h))

def All(~P: Nat -> Data, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+ +k:
      I.Both<P(1n+k), All(~P, k)>

def tab(~P: Nat -> Data, ~end: Nat, ~f: @+i: Nat -> N.lt(0n, i) -> N.le(i, end) -> P(i), n: Nat, +h: N.le(n, end)) -> All(~P, n):
  match n:
    case 0n:
      Unit{}
    case 1n+ +k:
      I.Both{f(1n+k, {==}, h), tab(~P, ~end, ~f, k, N.le_trans(k, 1n+k, end, N.le_succ(k), h))}

def at(~P: Nat -> Data, n: Nat, +i: Nat, all: All(~P, n), +lo: N.lt(0n, i), +hi: N.le(i, n)) -> P(i):
  match n:
    case 0n:
      Empty.absurd(P(i), N.lt_zero(0n)(N.lt_of_lt_of_le(0n, i, 0n, lo, hi)))
    case 1n+ +k:
      I.Both{yes, rest} = all
      O.split(b => P(i), Nat.is_lt(i, 1n+k),
        e => at(~P, k, i, rest, lo, N.le_of_lt_succ(i, k, e)),
        e => (%Equal.sym(Nat, i, 1n+k, N.le_antisymm(i, 1n+k, hi, N.le_of_not_lt(i, 1n+k, e))) : P(_); yes))

def mass(~T: Data, ~w: T -> Nat, +s: T, +xs: List<&2, T>, n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+ +k:
      Nat.add(w(M.at(T, s, xs, 1n+k)), mass(~T, ~w, s, xs, k))
