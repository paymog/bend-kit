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

def upper(+t: A.Tree<U32>, +i: U32, h: U32) -> U32:
  H.crc.high(h, W.lane(t, i), W.lane(t, U32.add(i, 2)))

def native_upper(+t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.upper(i, (W.arr(t), h)) == (W.arr(t), upper(t, i, h)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), i), (W.arr(t), W.lane(t, i)), W.get2(t, i)) :
    {H.crc.upper.lo(h, i, _) == (W.arr(t), upper(t, i, h)) : Array<U32> & U32}
  +j = U32.add(i, 2)
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), j), (W.arr(t), W.lane(t, j)), W.get2(t, j)) :
    {H.crc.upper.hi(h, W.lane(t, i), _) == (W.arr(t), upper(t, i, h)) : Array<U32> & U32}
  {==}

def both(+t: A.Tree<U32>, +i: U32, h: U32) -> U32:
  (upper(t, i, h) .^. step(t, U32.add(i, 4), 0) : U32)

def native_both(+t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.lower(i, H.crc.upper(i, (W.arr(t), h))) == (W.arr(t), both(t, i, h)) : Array<U32> & U32}:
  +j = U32.add(i, 4)
  +x = upper(t, i, h)
  %Equal.sym(Array<U32> & U32, H.crc.upper(i, (W.arr(t), h)), (W.arr(t), x), native_upper(t, i, h)) :
    {H.crc.lower(i, _) == (W.arr(t), both(t, i, h)) : Array<U32> & U32}
  %Equal.sym(Array<U32> & U32, H.crc.read16(j, (W.arr(t), 0)), (W.arr(t), step(t, j, 0)), native_step(t, j, 0)) :
    {H.crc.join(x, _) == (W.arr(t), both(t, i, h)) : Array<U32> & U32}
  {==}

def model(count: Nat, +t: A.Tree<U32>, +i: U32, h: U32) -> U32:
  match count:
    case 0n: h
    case 1n: step(t, i, h)
    case 2n+p: model(p, t, U32.add(U32.add(i, 4), 4), both(t, i, h))

def native(count: Nat, +t: A.Tree<U32>, +i: U32, +h: U32) ->
    {H.crc.fold16(count, (W.arr(t), h), i) == (W.arr(t), model(count, t, i, h)) : Array<U32> & U32}:
  match count:
    case 0n: {==}
    case 1n: native_step(t, i, h)
    case 2n+ +p:
      +j = U32.add(U32.add(i, 4), 4)
      +s = both(t, i, h)
      %Equal.sym(Array<U32> & U32, H.crc.lower(i, H.crc.upper(i, (W.arr(t), h))), (W.arr(t), s), native_both(t, i, h)) :
        {H.crc.fold16(p, _, j) == (W.arr(t), model(p, t, j, s)) : Array<U32> & U32}
      native(p, t, j, s)

def shared_step(~f: U32 -> @+a: H.W64 -> @+b: H.W64 -> U32, +t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +h: N.le(4n+U32.to_nat(i), P.q(n)), +state: U32) -> {f(state, W.lane(t, i), W.lane(t, U32.add(i, 2))) == f(state, W.lane(S.copy(n, t), i), W.lane(S.copy(n, t), U32.add(i, 2))) : U32}:
  +u = S.copy(n, t)
  +j = U32.add(i, 2)
  +x = U32.to_nat(i)
  +room = N.le_trans(2n+x, 4n+x, P.q(n), N.le_trans(2n+x, 3n+x, 4n+x, N.le_succ(2n+x), N.le_succ(3n+x)), h)
  +ej = P.after_nat(n, i, 2, lim, hu, room, P.strict(n, lim, fit))
  +hj : N.le(2n+U32.to_nat(j), P.q(n)) = (%Equal.sym(Nat, U32.to_nat(j), 2n+x, ej) : N.le(2n+_, P.q(n)); h)
  %P.lane(t, i, n, lim, hu, fit, room) : {f(state, W.lane(t, i), W.lane(t, j)) == f(state, _, W.lane(u, j)) : U32}
  Equal.cong(H.W64, U32, a => f(state, W.lane(t, i), a), W.lane(t, j), W.lane(u, j), P.lane(t, j, n, lim, hu, fit, hj))

def fold(count: Nat, +t: A.Tree<U32>, +i: U32, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    +h: P.Range(n, i, count, 4), +state: U32) -> {model(count, t, i, state) == model(count, S.copy(n, t), i, state) : U32}:
  match count:
    case 0n: {==}
    case 1n: shared_step(~H.crc.block, t, i, n, lim, hu, fit, P.first(n, i, 0n, 4, h), state)
    case 2n+ +p:
      +u = S.copy(n, t)
      +j = U32.add(i, 4)
      +k = U32.add(j, 4)
      +room = P.first(n, i, 1n+p, 4, h)
      +ej = P.after_nat(n, i, 4, lim, hu, room, P.strict(n, lim, fit))
      +rest = P.advance(n, i, 1n+p, 4, ej, h)
      +next = P.first(n, j, p, 4, rest)
      +ek = P.after_nat(n, j, 4, lim, hu, next, P.strict(n, lim, fit))
      %shared_step(~H.crc.high, t, i, n, lim, hu, fit, room, state) :
        {model(p, t, k, both(t, i, state)) == model(p, u, k, U32.xor(_, step(u, j, 0))) : U32}
      %shared_step(~H.crc.block, t, j, n, lim, hu, fit, next, 0) :
        {model(p, t, k, both(t, i, state)) == model(p, u, k, U32.xor(upper(t, i, state), _)) : U32}
      fold(p, t, k, n, lim, hu, fit, P.advance(n, j, p, 4, ek, rest), both(t, i, state))
