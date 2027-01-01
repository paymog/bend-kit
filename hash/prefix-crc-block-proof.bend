import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./prefix-fold-proof.bend as P
import ./slice-prefix-proof.bend as S
import ../lemmas/array.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def step(+t: A.Tree<U32>, +i: U32, h: U32) -> U32:
  H.crc.block(h, W.lane(t, i), W.lane(t, U32.add(i, 2)))

def native_step(+t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.read16(i, (W.arr(t), h)) == (W.arr(t), step(t, i, h)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), i), (W.arr(t), W.lane(t, i)), W.get2(t, i)) :
    {H.crc.read16.lo(h, i, _) == (W.arr(t), step(t, i, h)) : Array<U32> & U32}
  +j = U32.add(i, 2)
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), j), (W.arr(t), W.lane(t, j)), W.get2(t, j)) :
    {H.crc.read16.hi(h, W.lane(t, i), _) == (W.arr(t), step(t, i, h)) : Array<U32> & U32}
  {==}

def model(count: Nat, +t: A.Tree<U32>, +i: U32, h: U32) -> U32:
  match count:
    case 0n: h
    case 1n+p: model(p, t, U32.add(i, 4), step(t, i, h))

def native(count: Nat, +t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.fold16(count, (W.arr(t), h), i) == (W.arr(t), model(count, t, i, h)) : Array<U32> & U32}:
  match count:
    case 0n: {==}
    case 1n+ +p:
      +j = U32.add(i, 4)
      +s = step(t, i, h)
      %Equal.sym(Array<U32> & U32, H.crc.read16(i, (W.arr(t), h)), (W.arr(t), s), native_step(t, i, h)) :
        {H.crc.fold16(p, _, j) == (W.arr(t), model(p, t, j, s)) : Array<U32> & U32}
      native(p, t, j, s)

def shared_step(+t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +h: N.le(4n+U32.to_nat(i), P.q(n)), +state: U32) -> {step(t, i, state) == step(S.copy(n, t), i, state) : U32}:
  +u = S.copy(n, t)
  +j = U32.add(i, 2)
  +x = U32.to_nat(i)
  +room = N.le_trans(2n+x, 4n+x, P.q(n), N.le_trans(2n+x, 3n+x, 4n+x, N.le_succ(2n+x), N.le_succ(3n+x)), h)
  +ej = P.after_nat(n, i, 2, lim, hu, room, P.strict(n, lim, fit))
  +hj : N.le(2n+U32.to_nat(j), P.q(n)) = (%Equal.sym(Nat, U32.to_nat(j), 2n+x, ej) : N.le(2n+_, P.q(n)); h)
  %P.lane(t, i, n, lim, hu, fit, room) : {H.crc.block(state, W.lane(t, i), W.lane(t, j)) == H.crc.block(state, _, W.lane(u, j)) : U32}
  Equal.cong(H.W64, U32, a => H.crc.block(state, W.lane(t, i), a), W.lane(t, j), W.lane(u, j), P.lane(t, j, n, lim, hu, fit, hj))

def fold(count: Nat, +t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +h: P.Range(n, i, count, 4), +state: U32) -> {model(count, t, i, state) == model(count, S.copy(n, t), i, state) : U32}:
  match count:
    case 0n: {==}
    case 1n+ +p:
      +u = S.copy(n, t)
      +j = U32.add(i, 4)
      +room = P.first(n, i, p, 4, h)
      +ej = P.after_nat(n, i, 4, lim, hu, room, P.strict(n, lim, fit))
      %shared_step(t, i, n, lim, hu, fit, room, state) : {model(p, t, j, step(t, i, state)) == model(p, u, j, _) : U32}
      fold(p, t, j, n, lim, hu, fit, P.advance(n, i, p, 4, ej, h), step(t, i, state))
