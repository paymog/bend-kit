import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./prefix-fold-proof.bend as P
import ./prefix-tail-proof.bend as Tail
import ./slice-prefix-proof.bend as S
import ./tail-mask-proof.bend as M
import ../lemmas/array.bend as A
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bytes(+n: U32, +t: A.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, W.arr(t)}

def state(~T: Data, ~f: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, h: T) -> T:
  H.tail(~T, ~f, U32.to_nat(U32.and(n, 3)), W.word(t, U32.shrn(n, 2n)), h)

def native_tail(~T: Data, ~f: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, +h: T) ->
    {H.bytewise.rest(~T, ~f, n, (W.arr(t), h)) == (bytes(n, t), state(~T, ~f, n, t, h)) : Bytes.Bytes & T}:
  %A.tree_get(U32, t, U32.shrn(n, 2n)) :
    {H.bytewise.last(~T, ~f, n, h, _) == (bytes(n, t), state(~T, ~f, n, t, h)) : Bytes.Bytes & T}
  {==}

def native(~T: Data, ~f: T -> @+x: U32 -> T, ~w: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, +acc: T) ->
    {H.bytewise(~T, ~f, ~w, bytes(n, t), acc) == (bytes(n, t), state(~T, ~f, n, t, W.words(~T, ~w, P.q(n), t, 0, acc))) : Bytes.Bytes & T}:
  +h = W.words(~T, ~w, P.q(n), t, 0, acc)
  %Equal.sym(Array<U32> & T, H.wfrom(~T, ~w, P.q(n), W.arr(t), 0, acc), (W.arr(t), h), W.wfrom(~T, ~w, P.q(n), t, 0, acc)) :
    {H.bytewise.rest(~T, ~f, n, _) == (bytes(n, t), state(~T, ~f, n, t, h)) : Bytes.Bytes & T}
  native_tail(~T, ~f, n, t, h)

def tail(~T: Data, ~f: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, +acc: T, +lim: Nat,
    hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {state(~T, ~f, n, t, acc) == state(~T, ~f, n, S.copy(n, t), acc) : T}:
  M.fold(~T, ~f, U32.to_nat(U32.and(n, 3)), W.word(t, U32.shrn(n, 2n)), W.word(S.copy(n, t), U32.shrn(n, 2n)), acc, Tail.last(t, n, lim, hu, fit))

def words_bound(+n: U32) -> P.Range(n, 0, P.q(n), 1):
  +q = P.q(n)
  %Equal.sym(Nat, Nat.add(Nat.mul(q, 1n), 0n), Nat.mul(q, 1n), N.add_zero(Nat.mul(q, 1n))) : N.le(_, q)
  %Equal.sym(Nat, Nat.mul(q, 1n), q, N.mul_one(q)) : N.le(_, q)
  N.le_refl(q)

def equal(~T: Data, ~f: T -> @+x: U32 -> T, ~w: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, +acc: T, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {state(~T, ~f, n, t, W.words(~T, ~w, P.q(n), t, 0, acc)) == state(~T, ~f, n, S.copy(n, t), W.words(~T, ~w, P.q(n), S.copy(n, t), 0, acc)) : T}:
  +u = S.copy(n, t)
  +a = W.words(~T, ~w, P.q(n), t, 0, acc)
  %P.words(~T, ~w, P.q(n), t, 0, n, lim, hu, fit, words_bound(n), acc) : {state(~T, ~f, n, t, a) == state(~T, ~f, n, u, _) : T}
  tail(~T, ~f, n, t, a, lim, hu, fit)

def hash(~T: Data, ~f: T -> @+x: U32 -> T, ~w: T -> @+x: U32 -> T, +n: U32, +t: A.Tree<U32>, +acc: T, +lim: Nat,
    hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {Pair.snd(Bytes.Bytes, T, H.bytewise(~T, ~f, ~w, bytes(n, t), acc)) == Pair.snd(Bytes.Bytes, T, H.bytewise(~T, ~f, ~w, bytes(n, S.copy(n, t)), acc)) : T}:
  +u = S.copy(n, t)
  +a = state(~T, ~f, n, t, W.words(~T, ~w, P.q(n), t, 0, acc))
  +b = state(~T, ~f, n, u, W.words(~T, ~w, P.q(n), u, 0, acc))
  %Equal.sym(Bytes.Bytes & T, H.bytewise(~T, ~f, ~w, bytes(n, t), acc), (bytes(n, t), a), native(~T, ~f, ~w, n, t, acc)) :
    {Pair.snd(Bytes.Bytes, T, _) == Pair.snd(Bytes.Bytes, T, H.bytewise(~T, ~f, ~w, bytes(n, u), acc)) : T}
  %Equal.sym(Bytes.Bytes & T, H.bytewise(~T, ~f, ~w, bytes(n, u), acc), (bytes(n, u), b), native(~T, ~f, ~w, n, u, acc)) :
    {a == Pair.snd(Bytes.Bytes, T, _) : T}
  equal(~T, ~f, ~w, n, t, acc, lim, hu, fit)
