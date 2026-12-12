import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-lanes-proof.bend as P
import ../lemmas/array.bend as A
import ../bytes/append-proof.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def q(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(n, 2n))

def local(+i: U32, +n: U32, h: N.lt(U32.to_nat(i), q(n))) -> N.lt(P.offset(i, 3), U32.to_nat(n)):
  +x = U32.to_nat(i)
  +m = Nat.mul(x, 4n)
  +b : N.lt(P.offset(i, 3), Nat.mul(1n+x, 4n)) =
    (%Equal.sym(Nat, Nat.mul(1n+x, 4n), Nat.add(m, 4n), N.succ_mul(x, 4n)) : N.lt(P.offset(i, 3), _); N.add_lt_add_left(3n, 4n, m, {==}))
  N.lt_of_lt_of_le(P.offset(i, 3), Nat.mul(1n+x, 4n), U32.to_nat(n), b,
    N.le_trans(Nat.mul(1n+x, 4n), Nat.mul(q(n), 4n), U32.to_nat(n), N.mul_le_mul_right(1n+x, q(n), 4n, N.succ_le_of_lt(x, q(n), h)), B.copied_words_cover(n)))

def word(+t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    h: N.lt(U32.to_nat(i), q(n))) -> {W.word(t, i) == W.word(S.copy(n, t), i) : U32}:
  P.word(t, i, n, lim, hu, fit, local(i, n, h))

def Range(+n: U32, +i: U32, +count: Nat, +size: U32) -> Data:
  N.le(Nat.add(Nat.mul(count, U32.to_nat(size)), U32.to_nat(i)), q(n))

def first(+n: U32, +i: U32, +count: Nat, +size: U32, h: Range(n, i, 1n+count, size)) -> N.le(Nat.add(U32.to_nat(size), U32.to_nat(i)), q(n)):
  +x = U32.to_nat(i)
  +s = U32.to_nat(size)
  +a = Nat.mul(count, s)
  +b = Nat.mul(1n+count, s)
  N.le_trans(Nat.add(s, x), Nat.add(b, x), q(n),
    N.add_le_add_right(s, b, x,
      (%Equal.sym(Nat, b, Nat.add(a, s), N.succ_mul(count, s)) : N.le(s, _); B.le_add_left(s, a))), h)

def strict(+n: U32, +lim: Nat, fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) -> N.lt(q(n), lim):
  N.lt_of_le_of_lt(q(n), Nat.add(U32.to_nat(n), 3n), lim,
    N.le_trans(q(n), U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), B.shr2_le(n), N.le_add_right(U32.to_nat(n), 3n)), fit)

def after_nat(+n: U32, +i: U32, +size: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), h: N.le(Nat.add(U32.to_nat(size), U32.to_nat(i)), q(n)), hn: N.lt(q(n), lim)) ->
    {U32.to_nat(U32.add(i, size)) == Nat.add(U32.to_nat(size), U32.to_nat(i)) : Nat}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(size)
  +e = N.add_comm(b, a)
  +bound : N.lt(Nat.add(a, b), lim) = (%e : N.lt(_, lim); N.lt_of_le_of_lt(Nat.add(b, a), q(n), lim, h, hn))
  Equal.trans(Nat, U32.to_nat(U32.add(i, size)), Nat.add(a, b), Nat.add(b, a), P.add_at(i, size, lim, hu, bound),
    Equal.sym(Nat, Nat.add(b, a), Nat.add(a, b), e))

def advance(+n: U32, +i: U32, +count: Nat, +size: U32,
    e: {U32.to_nat(U32.add(i, size)) == Nat.add(U32.to_nat(size), U32.to_nat(i)) : Nat}, h: Range(n, i, 1n+count, size)) -> Range(n, U32.add(i, size), count, size):
  +m = Nat.mul(count, U32.to_nat(size))
  +x = U32.to_nat(i)
  +s = U32.to_nat(size)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, size)), Nat.add(s, x), e) : N.le(Nat.add(m, _), q(n))
  %N.add_assoc(m, s, x) : N.le(_, q(n))
  %N.succ_mul(count, s) : N.le(Nat.add(_, x), q(n))
  h

def word_first(+n: U32, +i: U32, h: N.le(1n+U32.to_nat(i), q(n))) -> N.lt(U32.to_nat(i), q(n)):
  N.lt_of_lt_of_le(U32.to_nat(i), 1n+U32.to_nat(i), q(n), N.lt_succ_self(U32.to_nat(i)), h)

def words(~T: Data, ~f: T -> @+x: U32 -> T, count: Nat, +t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +h: Range(n, i, count, 1), +acc: T) ->
    {W.words(~T, ~f, count, t, i, acc) == W.words(~T, ~f, count, S.copy(n, t), i, acc) : T}:
  match count:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.add(i, 1)
      +b = S.copy(n, t)
      +ha = first(n, i, p, 1, h)
      +e = after_nat(n, i, 1, lim, hu, ha, strict(n, lim, fit))
      +hw = word(t, i, n, lim, hu, fit, word_first(n, i, ha))
      %hw : {W.words(~T, ~f, p, t, j, f(acc, W.word(t, i))) == W.words(~T, ~f, p, b, j, f(acc, _)) : T}
      words(~T, ~f, p, t, j, n, lim, hu, fit, advance(n, i, p, 1, e, h), f(acc, W.word(t, i)))

def lane_eq(+a: A.Tree<U32>, +b: A.Tree<U32>, +i: U32, lo: {W.word(a, i) == W.word(b, i) : U32},
    hi: {W.word(a, U32.add(i, 1)) == W.word(b, U32.add(i, 1)) : U32}) -> {W.lane(a, i) == W.lane(b, i) : H.W64}:
  %lo : {H.W64{W.word(a, U32.add(i, 1)), W.word(a, i)} == H.W64{W.word(b, U32.add(i, 1)), _} : H.W64}
  %hi : {H.W64{W.word(a, U32.add(i, 1)), W.word(a, i)} == H.W64{_, W.word(a, i)} : H.W64}
  {==}

def lane_second(+n: U32, +i: U32, e: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}, h: N.le(2n+U32.to_nat(i), q(n))) -> N.lt(U32.to_nat(U32.add(i, 1)), q(n)):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), e) : N.lt(_, q(n))
  N.lt_of_lt_of_le(1n+U32.to_nat(i), 2n+U32.to_nat(i), q(n), N.lt_succ_self(1n+U32.to_nat(i)), h)

def lane(+t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +h: N.le(2n+U32.to_nat(i), q(n))) -> {W.lane(t, i) == W.lane(S.copy(n, t), i) : H.W64}:
  +x = U32.to_nat(i)
  +a = N.le_trans(1n+x, 2n+x, q(n), N.le_succ(1n+x), h)
  +e = after_nat(n, i, 1, lim, hu, a, strict(n, lim, fit))
  lane_eq(t, S.copy(n, t), i, word(t, i, n, lim, hu, fit, word_first(n, i, a)),
    word(t, U32.add(i, 1), n, lim, hu, fit, lane_second(n, i, e, h)))

def lanes(~T: Data, ~f: T -> @+x: H.W64 -> T, count: Nat, +t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), +h: Range(n, i, count, 2), +acc: T) ->
    {W.lanes(~T, ~f, count, t, i, acc) == W.lanes(~T, ~f, count, S.copy(n, t), i, acc) : T}:
  match count:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.add(i, 2)
      +b = S.copy(n, t)
      +ha = first(n, i, p, 2, h)
      +e = after_nat(n, i, 2, lim, hu, ha, strict(n, lim, fit))
      +hw = lane(t, i, n, lim, hu, fit, ha)
      %hw : {W.lanes(~T, ~f, p, t, j, f(acc, W.lane(t, i))) == W.lanes(~T, ~f, p, b, j, f(acc, _)) : T}
      lanes(~T, ~f, p, t, j, n, lim, hu, fit, advance(n, i, p, 2, e, h), f(acc, W.lane(t, i)))
