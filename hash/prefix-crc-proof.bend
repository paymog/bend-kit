import Base
import ./hash.bend as H
import ./crc-braid-proof.bend as Braid
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-fold-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-crc-block-proof.bend as C
import ./prefix-bytewise-proof.bend as B
import ../lemmas/array.bend as A
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def blocks(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(n, 4n))

def lanes(+n: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(n, 3n), 1))

def words(+n: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(n, 2n), 1))

def i4(+n: U32) -> U32:
  U32.shln(U32.shrn(n, 4n), 2n)

def i2(+n: U32) -> U32:
  U32.shln(U32.shrn(n, 3n), 1n)

def state4(+t: A.Tree<U32>, +n: U32) -> U32:
  C.model(blocks(n), t, 0, 4294967295)

def state2(+t: A.Tree<U32>, +n: U32, h: U32) -> U32:
  W.lanes(~U32, ~H.crc.lane, lanes(n), t, i4(n), h)

def state1(+t: A.Tree<U32>, +n: U32, h: U32) -> U32:
  W.words(~U32, ~H.crc.word, words(n), t, i2(n), h)

def state(+t: A.Tree<U32>, +n: U32) -> U32:
  B.state(~U32, ~H.crc.byte, n, t, state1(t, n, state2(t, n, state4(t, n))))

def native1(+t: A.Tree<U32>, +n: U32, +h: U32) ->
    {H.crc.rest(n, (W.arr(t), h)) == (B.bytes(n, t), B.state(~U32, ~H.crc.byte, n, t, state1(t, n, h))) : Bytes.Bytes & U32}:
  +a = state1(t, n, h)
  %Equal.sym(Array<U32> & U32, H.wfrom(~U32, ~H.crc.word, words(n), W.arr(t), i2(n), h), (W.arr(t), a), W.wfrom(~U32, ~H.crc.word, words(n), t, i2(n), h)) :
    {H.bytewise.rest(~U32, ~H.crc.byte, n, _) == (B.bytes(n, t), B.state(~U32, ~H.crc.byte, n, t, a)) : Bytes.Bytes & U32}
  B.native_tail(~U32, ~H.crc.byte, n, t, a)

def native2(+t: A.Tree<U32>, +n: U32, +h: U32) ->
    {H.crc.rest16(n, (W.arr(t), h)) == (B.bytes(n, t), B.state(~U32, ~H.crc.byte, n, t, state1(t, n, state2(t, n, h)))) : Bytes.Bytes & U32}:
  +a = state2(t, n, h)
  %Equal.sym(Array<U32> & U32, H.dfrom(~U32, ~H.crc.lane, lanes(n), W.arr(t), i4(n), h), (W.arr(t), a), W.dfrom(~U32, ~H.crc.lane, lanes(n), t, i4(n), h)) :
    {H.crc.rest(n, _) == (B.bytes(n, t), B.state(~U32, ~H.crc.byte, n, t, state1(t, n, a))) : Bytes.Bytes & U32}
  native1(t, n, a)

def native4(+t: A.Tree<U32>, +n: U32) ->
    {H.crc.rest16(n, H.crc.fold16(blocks(n), (W.arr(t), 4294967295), 0)) == (B.bytes(n, t), state(t, n)) : Bytes.Bytes & U32}:
  +a = state4(t, n)
  %Equal.sym(Array<U32> & U32, H.crc.fold16(blocks(n), (W.arr(t), 4294967295), 0), (W.arr(t), a), C.native(blocks(n), t, 0, 4294967295)) :
    {H.crc.rest16(n, _) == (B.bytes(n, t), state(t, n)) : Bytes.Bytes & U32}
  native2(t, n, a)

def after_same(+t: A.Tree<U32>, +n: U32, +h: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    r2: P.Range(n, i4(n), lanes(n), 2), r1: P.Range(n, i2(n), words(n), 1)) ->
    {B.state(~U32, ~H.crc.byte, n, t, state1(t, n, state2(t, n, h))) ==
     B.state(~U32, ~H.crc.byte, n, S.copy(n, t), state1(S.copy(n, t), n, state2(S.copy(n, t), n, h))) : U32}:
  +u = S.copy(n, t)
  +a = state2(t, n, h)
  %P.lanes(~U32, ~H.crc.lane, lanes(n), t, i4(n), n, lim, hu, fit, r2, h) :
    {B.state(~U32, ~H.crc.byte, n, t, state1(t, n, a)) == B.state(~U32, ~H.crc.byte, n, u, state1(u, n, _)) : U32}
  %P.words(~U32, ~H.crc.word, words(n), t, i2(n), n, lim, hu, fit, r1, a) :
    {B.state(~U32, ~H.crc.byte, n, t, state1(t, n, a)) == B.state(~U32, ~H.crc.byte, n, u, _) : U32}
  B.tail(~U32, ~H.crc.byte, n, t, state1(t, n, a), lim, hu, fit)

def state_same(+t: A.Tree<U32>, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    ranges: P.Range(n, 0, blocks(n), 4) & P.Range(n, i4(n), lanes(n), 2) & P.Range(n, i2(n), words(n), 1)) ->
    {state(t, n) == state(S.copy(n, t), n) : U32}:
  (r4, rest) = ranges
  (r2, r1) = rest
  +u = S.copy(n, t)
  +h = state4(t, n)
  %C.fold(blocks(n), t, 0, n, lim, hu, fit, r4, 4294967295) :
    {state(t, n) == B.state(~U32, ~H.crc.byte, n, u, state1(u, n, state2(u, n, _))) : U32}
  after_same(t, n, h, lim, hu, fit, r2, r1)

def flip(x: U32) -> U32:
  U32.xor(x, 4294967295)

def result(b: Bytes.Bytes & U32) -> U32:
  H.v32(H.crc.fin(b))

def finish_same(a: Bytes.Bytes & U32, b: Bytes.Bytes & U32, e: {Pair.snd(Bytes.Bytes, U32, a) == Pair.snd(Bytes.Bytes, U32, b) : U32}) ->
    {result(a) == result(b) : U32}:
  match a b:
    case Tuple{x, h} Tuple{y, k}:
      Equal.cong(U32, U32, flip, h, k, e)

def short(+t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v32(H.crc.choose(True{}, n, W.arr(t))) == H.v32(H.crc.choose(True{}, n, W.arr(S.copy(n, t)))) : U32}:
  finish_same(H.bytewise(~U32, ~H.crc.byte, ~H.crc.word, B.bytes(n, t), 4294967295),
    H.bytewise(~U32, ~H.crc.byte, ~H.crc.word, B.bytes(n, S.copy(n, t)), 4294967295),
    B.hash(~U32, ~H.crc.byte, ~H.crc.word, n, t, 4294967295, lim, hu, fit))

def long(+t: A.Tree<U32>, +n: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v32(H.crc.choose(False{}, n, W.arr(t))) == H.v32(H.crc.choose(False{}, n, W.arr(S.copy(n, t)))) : U32}:
  +u = S.copy(n, t)
  %Braid.long(n, t) : {H.v32(_) == H.v32(H.crc.choose(False{}, n, W.arr(u))) : U32}
  %Braid.long(n, u) : {H.v32(H.crc.fin(H.crc.rest16(n, H.crc.fold16(blocks(n), (W.arr(t), 4294967295), 0)))) == H.v32(_) : U32}
  -a = H.crc.rest16(n, H.crc.fold16(blocks(n), (W.arr(t), 4294967295), 0))
  -b = H.crc.rest16(n, H.crc.fold16(blocks(n), (W.arr(u), 4294967295), 0))
  %Equal.sym(Bytes.Bytes & U32, a, (B.bytes(n, t), state(t, n)), native4(t, n)) : {result(_) == result(b) : U32}
  %Equal.sym(Bytes.Bytes & U32, b, (B.bytes(n, u), state(u, n)), native4(u, n)) : {flip(state(t, n)) == result(_) : U32}
  Equal.cong(U32, U32, flip, state(t, n), state(u, n), state_same(t, n, lim, hu, fit, X.crc_bounds(n, lim, hu, fit)))

def branch(small: Bool, +t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v32(H.crc.choose(small, n, W.arr(t))) == H.v32(H.crc.choose(small, n, W.arr(S.copy(n, t)))) : U32}:
  match small:
    case True{}: short(t, n, lim, hu, fit)
    case False{}: long(t, n, lim, hu, fit)

def hash(+t: A.Tree<U32>, +n: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v32(H.crc32(B.bytes(n, t))) == H.v32(H.crc32(B.bytes(n, S.copy(n, t)))) : U32}:
  branch(U32.is_lt(n, 32), t, n, lim, hu, fit)
