import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F

def empty(z: Bool) -> Nat:
  match z:
    case True{}:
      1n
    case False{}:
      0n

def free(t: A.Tree) -> Nat:
  match t:
    case A.Leaf{v}:
      empty(U32.is_eq(v, 0))
    case A.Node{a, b}:
      Nat.add(free(a), free(b))

def full(+d: Nat) -> {free(A.zeros(d)) == L.pow2(d) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      +z = free(A.zeros(p))
      %Equal.sym(Nat, z, L.pow2(p), full(p)) : {Nat.add(_, _) == Nat.double(L.pow2(p)) : Nat}
      Equal.sym(Nat, Nat.double(L.pow2(p)), Nat.add(L.pow2(p), L.pow2(p)), N.double_eq_add(L.pow2(p)))

def consume_go(+t: A.Tree, +n: U32, +i: U32, +v: U32, z: Bool,
    e: {U32.is_eq(A.get.go(t, n, i, z), 0) == True{} : Bool}, nz: {U32.is_eq(v, 0) == False{} : Bool}) ->
    {free(t) == 1n+free(A.set.go(t, n, i, v, z)) : Nat}:
  match t z:
    case A.Leaf{+x} _:
      %Equal.sym(Bool, U32.is_eq(x, 0), True{}, e) : {empty(_) == 1n+empty(U32.is_eq(v, 0)) : Nat}
      %Equal.sym(Bool, U32.is_eq(v, 0), False{}, nz) : {1n == 1n+empty(_) : Nat}
      {==}
    case A.Node{+a, +b} True{}:
      +h = U32.shr(n)
      +lo = U32.is_lt(i, U32.shr(h))
      +a2 = A.set.go(a, h, i, v, lo)
      %Equal.sym(Nat, free(a), 1n+free(a2), consume_go(a, h, i, v, lo, e, nz)) : {Nat.add(_, free(b)) == 1n+Nat.add(free(a2), free(b)) : Nat}
      {==}
    case A.Node{+a, +b} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +lo = U32.is_lt(j, U32.shr(h))
      +b2 = A.set.go(b, h, j, v, lo)
      %Equal.sym(Nat, free(b), 1n+free(b2), consume_go(b, h, j, v, lo, e, nz)) : {Nat.add(free(a), _) == 1n+Nat.add(free(a), free(b2)) : Nat}
      N.add_succ(free(a), free(b2))

def consume(+t: A.Tree, +i: U32, +v: U32, e: {U32.is_eq(A.get(t, i), 0) == True{} : Bool}, nz: {U32.is_eq(v, 0) == False{} : Bool}) ->
    {free(t) == 1n+free(A.set(t, i, v)) : Nat}:
  +n = A.size(t)
  +j = U32.and(i, U32.sub(n, 1))
  consume_go(t, n, j, v, U32.is_lt(j, U32.shr(n)), e, nz)

def flag(b: Bool, +base: U32, e: {U32.is_eq(R.pointer(base), 0) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, F.nonzero(base, Count.same_index(R.pointer(base), 0, e)))
