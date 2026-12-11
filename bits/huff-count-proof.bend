import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A

def bounded(xs: List<&2, B.Code>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{B.Code{s, k}, tail}:
      (N.lt(U32.to_nat(k), 32n)) & bounded(tail)

def bump(zero: Bool, +t: A.Tree, +k: U32) -> A.Tree:
  match zero:
    case True{}:
      t
    case False{}:
      A.set(t, k, U32.add(A.get(t, k), 1))

def table(xs: List<&2, B.Code>, t: A.Tree) -> A.Tree:
  match xs:
    case Nil{}:
      t
    case Con{B.Code{s, +k}, tail}:
      table(tail, bump(U32.is_eq(k, 0), t, k))

def bump_bridge(zero: Bool, +t: A.Tree, +k: U32) ->
    {B.count.if(zero, A.build(t), k) == A.build(bump(zero, t, k)) : Array<U32>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, A.build(t), k), (A.build(t), A.get(t, k)), A.get_bridge(t, k)) :
        {B.count.of(k, _) == A.build(bump(False{}, t, k)) : Array<U32>}
      A.set_bridge(t, k, U32.add(A.get(t, k), 1))

def bridge(xs: List<&2, B.Code>, +t: A.Tree) -> {B.count(xs, A.build(t)) == A.build(table(xs, t)) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Code{s, +k}, +tail}:
      +zero = U32.is_eq(k, 0)
      %Equal.sym(Array<U32>, B.count.if(zero, A.build(t), k), A.build(bump(zero, t, k)), bump_bridge(zero, t, k)) :
        {B.count(tail, _) == A.build(table(tail, bump(zero, t, k))) : Array<U32>}
      bridge(tail, bump(zero, t, k))

def bump_shape(zero: Bool, +t: A.Tree, +k: U32, sh: A.shape(5n, t)) -> A.shape(5n, bump(zero, t, k)):
  match zero:
    case True{}:
      sh
    case False{}:
      A.set_shape(5n, t, k, U32.add(A.get(t, k), 1), sh)

def hit(zero: Bool, same: Bool) -> Bool:
  match zero same:
    case False{} True{}:
      True{}
    case _ _:
      False{}

def one(zero: Bool, same: Bool, +v: U32) -> U32:
  Bool.pick(U32, hit(zero, same), U32.add(v, 1), v)

def hits(xs: List<&2, B.Code>, +q: U32, n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{B.Code{s, +k}, tail}:
      hits(tail, q, one(U32.is_eq(k, 0), U32.is_eq(k, q), n))

def same_index(+k: U32, +q: U32, e: {U32.is_eq(k, q) == True{} : Bool}) -> {k == q : U32}:
  L.u32_to_nat_inj(k, q, N.eq_of_is_eq(U32.to_nat(k), U32.to_nat(q),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(k), U32.to_nat(q)), U32.is_eq(k, q), True{},
      Equal.sym(Bool, U32.is_eq(k, q), Nat.is_eq(U32.to_nat(k), U32.to_nat(q)), L.u32_is_eq_nat(k, q)), e)))

def bump_read(zero: Bool, same: Bool, +t: A.Tree, +k: U32, +q: U32,
    +hk: N.lt(U32.to_nat(k), 32n), +hq: N.lt(U32.to_nat(q), 32n), sh: A.shape(5n, t),
    e: {U32.is_eq(k, q) == same : Bool}) -> {A.get(bump(zero, t, k), q) == one(zero, same, A.get(t, q)) : U32}:
  match zero same:
    case True{} _:
      {==}
    case False{} True{}:
      %same_index(k, q, e) : {A.get(A.set(t, k, U32.add(A.get(t, k), 1)), _) == U32.add(A.get(t, _), 1) : U32}
      A.get_set(t, k, U32.add(A.get(t, k), 1))
    case False{} False{}:
      A.frame(5n, t, k, q, U32.add(A.get(t, k), 1), sh, {==}, hk, hq, e)

def read_step(+t: A.Tree, +k: U32, +q: U32, +tail: List<&2, B.Code>, hk: N.lt(U32.to_nat(k), 32n), hq: N.lt(U32.to_nat(q), 32n),
    sh: A.shape(5n, t) & A.shape(5n, t),
    next: A.shape(5n, bump(U32.is_eq(k, 0), t, k)) -> {A.get(table(tail, bump(U32.is_eq(k, 0), t, k)), q) == hits(tail, q, A.get(bump(U32.is_eq(k, 0), t, k), q)) : U32}) ->
    {A.get(table(tail, bump(U32.is_eq(k, 0), t, k)), q) == hits(tail, q, one(U32.is_eq(k, 0), U32.is_eq(k, q), A.get(t, q))) : U32}:
  (s1, s2) = sh
  +zero = U32.is_eq(k, 0)
  %bump_read(zero, U32.is_eq(k, q), t, k, q, hk, hq, s1, {==}) :
    {A.get(table(tail, bump(zero, t, k)), q) == hits(tail, q, _) : U32}
  next(bump_shape(zero, t, k, s2))

def read(xs: List<&2, B.Code>, +t: A.Tree, +q: U32, +hq: N.lt(U32.to_nat(q), 32n), sh: A.shape(5n, t), b: bounded(xs)) ->
    {A.get(table(xs, t), q) == hits(xs, q, A.get(t, q)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Code{s, +k}, +tail}:
      (hk, tail_ok) = b
      read_step(t, k, q, tail, hk, hq, A.shape_copy(5n, t, sh),
        s => read(tail, bump(U32.is_eq(k, 0), t, k), q, hq, s, tail_ok))

def read_zero(+xs: List<&2, B.Code>, +q: U32, hq: N.lt(U32.to_nat(q), 32n), b: bounded(xs)) ->
    {Array.get(U32, B.count(xs, Array.new(U32, 5n, 0)), q) == (A.build(table(xs, A.zeros(5n))), hits(xs, q, 0)) : Array<U32> & U32}:
  %Equal.sym(Array<U32>, A.build(A.zeros(5n)), Array.new(U32, 5n, 0), A.zeros_bridge(5n)) :
    {Array.get(U32, B.count(xs, _), q) == (A.build(table(xs, A.zeros(5n))), hits(xs, q, 0)) : Array<U32> & U32}
  %Equal.sym(Array<U32>, B.count(xs, A.build(A.zeros(5n))), A.build(table(xs, A.zeros(5n))), bridge(xs, A.zeros(5n))) :
    {Array.get(U32, _, q) == (A.build(table(xs, A.zeros(5n))), hits(xs, q, 0)) : Array<U32> & U32}
  %A.zeros_get(5n, q) : {Array.get(U32, A.build(table(xs, A.zeros(5n))), q) == (A.build(table(xs, A.zeros(5n))), hits(xs, q, _)) : Array<U32> & U32}
  %read(xs, A.zeros(5n), q, hq, A.zeros_shape(5n), b) :
    {Array.get(U32, A.build(table(xs, A.zeros(5n))), q) == (A.build(table(xs, A.zeros(5n))), _) : Array<U32> & U32}
  A.get_bridge(table(xs, A.zeros(5n)), q)
