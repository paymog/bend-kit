import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-count-proof.bend as Count
import ./huff-count-nat-proof.bend as Exact
import ./huff-cursors-proof.bend as C

def pick_value(same: Bool, v: U32, es: List<&2, Nat>) -> List<&2, Nat>:
  match same:
    case True{}:
      Con{U32.to_nat(v), es}
    case False{}:
      es

def values(es: List<&2, B.Encoding>, +q: U32) -> List<&2, Nat>:
  match es:
    case Nil{}:
      Nil{}
    case Con{B.Encoding{s, l, v}, t}:
      pick_value(U32.is_eq(l, q), v, values(t, q))

def consecutive(n: Nat, start: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      +start = start
      Con{start, consecutive(p, 1n+start)}

def hit_bound(+a: Nat, +b: Nat, +limit: Nat, h: N.lt(Nat.add(a, 1n+b), limit)) -> N.lt(1n+a, limit):
  N.lt_of_le_of_lt(1n+a, 1n+Nat.add(a, b), limit, N.le_add_right(1n+a, b), Exact.succ_bound(a, b, limit, h))

def bump_same(+n: A.Tree, +l: U32, +q: U32, eq: {l == q : U32}) -> {A.get(C.bump(n, l), q) == U32.add(A.get(n, q), 1) : U32}:
  %Equal.sym(U32, l, q, eq) : {A.get(C.bump(n, _), q) == U32.add(A.get(n, q), 1) : U32}
  A.get_set(n, q, U32.add(A.get(n, q), 1))

def hit_read(+n: A.Tree, +l: U32, +q: U32, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, e: {l == q : U32},
    h: N.lt(1n+U32.to_nat(A.get(n, q)), limit)) -> {U32.to_nat(A.get(C.bump(n, l), q)) == 1n+U32.to_nat(A.get(n, q)) : Nat}:
  %Equal.sym(U32, A.get(C.bump(n, l), q), U32.add(A.get(n, q), 1), bump_same(n, l, q, e)) : {U32.to_nat(_) == 1n+U32.to_nat(A.get(n, q)) : Nat}
  Exact.inc(A.get(n, q), limit, width, h)

def previous(+n: A.Tree, +l: U32, +q: U32, +t: List<&2, B.Code>, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +b: N.lt(Nat.add(U32.to_nat(A.get(n, q)), 1n+Exact.tally(t, q)), limit), +eq: {l == q : U32},
    tail: N.lt(Nat.add(U32.to_nat(A.get(C.bump(n, l), q)), Exact.tally(t, q)), limit) ->
      {values(C.ordered(t, C.bump(n, l)), q) == consecutive(Exact.tally(t, q), U32.to_nat(A.get(C.bump(n, l), q))) : List<&2, Nat>}) ->
    {values(C.ordered(t, C.bump(n, l)), q) == consecutive(Exact.tally(t, q), 1n+U32.to_nat(A.get(n, q))) : List<&2, Nat>}:
  +a = U32.to_nat(A.get(n, q))
  +k = Exact.tally(t, q)
  +e = hit_read(n, l, q, limit, width, eq, hit_bound(a, k, limit, b))
  %e : {values(C.ordered(t, C.bump(n, l)), q) == consecutive(k, _) : List<&2, Nat>}
  tail((%Equal.sym(Nat, U32.to_nat(A.get(C.bump(n, l), q)), 1n+a, e) : N.lt(Nat.add(_, k), limit); Exact.succ_bound(a, k, limit, b)))

def written(same: Bool, +n: A.Tree, +s: U32, +l: U32, +q: U32, +t: List<&2, B.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    eq: {U32.is_eq(l, q) == same : Bool}, hl: N.lt(U32.to_nat(l), 32n), hq: N.lt(U32.to_nat(q), 32n), sh: A.shape(5n, n) & A.shape(5n, n),
    b: N.lt(Nat.add(U32.to_nat(A.get(n, q)), Exact.add_hit(same, Exact.tally(t, q))), limit),
    tail: A.shape(5n, C.bump(n, l)) -> N.lt(Nat.add(U32.to_nat(A.get(C.bump(n, l), q)), Exact.tally(t, q)), limit) ->
      {values(C.ordered(t, C.bump(n, l)), q) == consecutive(Exact.tally(t, q), U32.to_nat(A.get(C.bump(n, l), q))) : List<&2, Nat>}) ->
    {pick_value(same, A.get(n, l), values(C.ordered(t, C.bump(n, l)), q)) == consecutive(Exact.add_hit(same, Exact.tally(t, q)), U32.to_nat(A.get(n, q))) : List<&2, Nat>}:
  match same:
    case True{}:
      (sx, sy) = sh
      +e = Count.same_index(l, q, eq)
      +v = U32.add(A.get(n, l), 1)
      %Equal.sym(U32, l, q, e) : {Con{U32.to_nat(A.get(n, _)), values(C.ordered(t, C.bump(n, l)), q)} ==
        Con{U32.to_nat(A.get(n, q)), consecutive(Exact.tally(t, q), 1n+U32.to_nat(A.get(n, q)))} : List<&2, Nat>}
      Equal.cong(List<&2, Nat>, List<&2, Nat>, xs => Con{U32.to_nat(A.get(n, q)), xs},
        values(C.ordered(t, C.bump(n, l)), q), consecutive(Exact.tally(t, q), 1n+U32.to_nat(A.get(n, q))),
        previous(n, l, q, t, limit, width, b, e, tail(A.set_shape(5n, n, l, v, sy))))
    case False{}:
      (sx, sy) = sh
      +v = U32.add(A.get(n, l), 1)
      +e = A.frame(5n, n, l, q, v, sx, {==}, hl, hq, eq)
      %e : {values(C.ordered(t, C.bump(n, l)), q) == consecutive(Exact.tally(t, q), U32.to_nat(_)) : List<&2, Nat>}
      tail(A.set_shape(5n, n, l, v, sy),
        (%Equal.sym(U32, A.get(C.bump(n, l), q), A.get(n, q), e) : N.lt(Nat.add(U32.to_nat(_), Exact.tally(t, q)), limit); b))

def branch(zero: Bool, +n: A.Tree, +s: U32, +l: U32, +q: U32, +t: List<&2, B.Code>, +limit: Nat, width: {L.pow2(32n) == limit : Nat},
    hl: N.lt(U32.to_nat(l), 32n), hq: N.lt(U32.to_nat(q), 32n), sh: A.shape(5n, n),
    b: N.lt(Nat.add(U32.to_nat(A.get(n, q)), Exact.add_hit(Count.hit(zero, U32.is_eq(l, q)), Exact.tally(t, q))), limit),
    tail: @a: A.Tree -> A.shape(5n, a) -> N.lt(Nat.add(U32.to_nat(A.get(a, q)), Exact.tally(t, q)), limit) ->
      {values(C.ordered(t, a), q) == consecutive(Exact.tally(t, q), U32.to_nat(A.get(a, q))) : List<&2, Nat>}) ->
    {values(C.pick(List<&2, B.Encoding>, zero, u => C.ordered(t, n), u => Con{C.stamp(n, s, l), C.ordered(t, C.bump(n, l))}), q) ==
      consecutive(Exact.add_hit(Count.hit(zero, U32.is_eq(l, q)), Exact.tally(t, q)), U32.to_nat(A.get(n, q))) : List<&2, Nat>}:
  match zero:
    case True{}:
      tail(n, sh, b)
    case False{}:
      written(U32.is_eq(l, q), n, s, l, q, t, limit, width, {==}, hl, hq, A.shape_copy(5n, n, sh), b, tail(C.bump(n, l)))

def exact(xs: List<&2, B.Code>, +n: A.Tree, +q: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, +hq: N.lt(U32.to_nat(q), 32n), sh: A.shape(5n, n),
    ok: Count.bounded(xs), b: N.lt(Nat.add(U32.to_nat(A.get(n, q)), Exact.tally(xs, q)), limit)) ->
    {values(C.ordered(xs, n), q) == consecutive(Exact.tally(xs, q), U32.to_nat(A.get(n, q))) : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{B.Code{+s, +l}, +t}:
      (hl, ht) = ok
      branch(U32.is_eq(l, 0), n, s, l, q, t, limit, width, hl, hq, sh, b, a => sa => room => exact(t, a, q, limit, width, hq, sa, ht, room))
