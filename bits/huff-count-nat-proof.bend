import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./huff-count-proof.bend as C

def add_hit(on: Bool, n: Nat) -> Nat:
  match on:
    case True{}:
      1n+n
    case False{}:
      n

def tally(xs: List<&2, B.Code>, +q: U32) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{B.Code{s, +k}, t}:
      add_hit(C.hit(U32.is_eq(k, 0), U32.is_eq(k, q)), tally(t, q))

def nat_tally(xs: List<&2, B.Code>, i: Nat) -> Nat:
  tally(xs, U32.from_nat(i))

def word_hit(on: Bool, +a: U32) -> U32:
  Bool.pick(U32, on, U32.add(a, 1), a)

def below(+a: Nat, +limit: Nat, e: {L.pow2(32n) == limit : Nat}, h: N.lt(a, limit)) -> N.lt(a, L.pow2(32n)):
  %Equal.sym(Nat, L.pow2(32n), limit, e) : N.lt(a, _)
  h

def add(+a: U32, +b: U32, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, h: N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a, b, below(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit, width, h))

def inc(+a: U32, +limit: Nat, e: {L.pow2(32n) == limit : Nat}, h: N.lt(1n+U32.to_nat(a), limit)) ->
    {U32.to_nat(U32.add(a, 1)) == 1n+U32.to_nat(a) : Nat}:
  +n = U32.to_nat(a)
  +add_one = N.add_comm(n, 1n)
  bnd : N.lt(Nat.add(n, 1n), limit) = (%Equal.sym(Nat, Nat.add(n, 1n), 1n+n, add_one) : N.lt(_, limit); h)
  %add_one : {U32.to_nat(U32.add(a, 1)) == _ : Nat}
  add(a, 1, limit, e, bnd)

def succ_bound(+n: Nat, +len: Nat, +limit: Nat, h: N.lt(Nat.add(n, 1n+len), limit)) -> N.lt(1n+Nat.add(n, len), limit):
  %N.add_succ(n, len) : N.lt(_, limit)
  h

def after_hit(on: Bool, +a: U32, +t: List<&2, B.Code>, +q: U32, +limit: Nat, +e: {L.pow2(32n) == limit : Nat},
    +h: N.lt(Nat.add(U32.to_nat(a), 1n+List.length(&2, B.Code, t)), limit),
    next: @b: U32 -> N.lt(Nat.add(U32.to_nat(b), List.length(&2, B.Code, t)), limit) ->
      {U32.to_nat(C.hits(t, q, b)) == Nat.add(U32.to_nat(b), tally(t, q)) : Nat}) ->
    {U32.to_nat(C.hits(t, q, word_hit(on, a))) == Nat.add(U32.to_nat(a), add_hit(on, tally(t, q))) : Nat}:
  match on:
    case False{}:
      +n = U32.to_nat(a)
      +len = List.length(&2, B.Code, t)
      bound = succ_bound(n, len, limit, h)
      next(a, N.lt_of_le_of_lt(Nat.add(n, len), 1n+Nat.add(n, len), limit, N.le_succ(Nat.add(n, len)), bound))
    case True{}:
      +n = U32.to_nat(a)
      +len = List.length(&2, B.Code, t)
      +bound = succ_bound(n, len, limit, h)
      +b = U32.add(a, 1)
      +eb = inc(a, limit, e, N.lt_of_le_of_lt(1n+n, 1n+Nat.add(n, len), limit, N.le_add_right(1n+n, len), bound))
      +rest = tally(t, q)
      %Equal.sym(Nat, Nat.add(n, 1n+rest), 1n+Nat.add(n, rest), N.add_succ(n, rest)) :
        {U32.to_nat(C.hits(t, q, b)) == _ : Nat}
      %eb : {U32.to_nat(C.hits(t, q, b)) == Nat.add(_, rest) : Nat}
      next(b, (%Equal.sym(Nat, U32.to_nat(b), 1n+n, eb) : N.lt(Nat.add(_, len), limit); bound))

def exact(xs: List<&2, B.Code>, +q: U32, +a: U32, +limit: Nat, +e: {L.pow2(32n) == limit : Nat},
    h: N.lt(Nat.add(U32.to_nat(a), List.length(&2, B.Code, xs)), limit)) ->
    {U32.to_nat(C.hits(xs, q, a)) == Nat.add(U32.to_nat(a), tally(xs, q)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), N.add_zero(U32.to_nat(a)))
    case Con{B.Code{s, +k}, +t}:
      after_hit(C.hit(U32.is_eq(k, 0), U32.is_eq(k, q)), a, t, q, limit, e, h,
        b => bound => exact(t, q, b, limit, e, bound))
