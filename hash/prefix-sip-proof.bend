import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-fold-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-pair-tail-proof.bend as E
import ./prefix-bytewise-proof.bend as B
import ../lemmas/array.bend as A
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def count(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(n, 3n))

def init(+k0: H.W64, +k1: H.W64) -> H.S4:
  H.S4{H.W64.xor(k0, H.W64{1936682341, 1886610805}), H.W64.xor(k1, H.W64{1685025377, 1852075885}),
    H.W64.xor(k0, H.W64{1819895653, 1852142177}), H.W64.xor(k1, H.W64{1952801890, 2037671283})}

def state(~c: Nat, +t: A.Tree<U32>, +n: U32, s: H.S4) -> H.S4:
  W.lanes(~H.S4, ~(h => m => H.sip.block(~c, h, m)), count(n), t, 0, s)

def finish(~c: Nat, ~d: Nat, +t: A.Tree<U32>, +n: U32, s: H.S4) -> H.W64:
  H.sip.end(~d, H.sip.block(~c, s, E.kept(t, n)))

def native_finish(~c: Nat, ~d: Nat, +t: A.Tree<U32>, +n: U32, +s: H.S4) ->
    {H.sip.rest(~c, ~d, n, (W.arr(t), s)) == (B.bytes(n, t), finish(~c, ~d, t, n, s)) : Bytes.Bytes & H.W64}:
  +i = E.idx(n)
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), i), (W.arr(t), W.lane(t, i)), W.get2(t, i)) :
    {H.sip.last(~c, ~d, n, _, s) == (B.bytes(n, t), finish(~c, ~d, t, n, s)) : Bytes.Bytes & H.W64}
  {==}

def native(~c: Nat, ~d: Nat, +t: A.Tree<U32>, +n: U32, +k0: H.W64, +k1: H.W64) ->
    {H.sip.hash(~c, ~d, B.bytes(n, t), k0, k1) == (B.bytes(n, t), finish(~c, ~d, t, n, state(~c, t, n, init(k0, k1)))) : Bytes.Bytes & H.W64}:
  +a = init(k0, k1)
  +s = state(~c, t, n, a)
  %Equal.sym(Array<U32> & H.S4, H.dfrom(~H.S4, ~(h => m => H.sip.block(~c, h, m)), count(n), W.arr(t), 0, a), (W.arr(t), s),
    W.dfrom(~H.S4, ~(h => m => H.sip.block(~c, h, m)), count(n), t, 0, a)) :
    {H.sip.rest(~c, ~d, n, _) == (B.bytes(n, t), finish(~c, ~d, t, n, s)) : Bytes.Bytes & H.W64}
  native_finish(~c, ~d, t, n, s)

def state_same(~c: Nat, +t: A.Tree<U32>, +n: U32, +s: H.S4, +lim: Nat, hu: N.le(lim, L.pow2(32n)), fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {state(~c, t, n, s) == state(~c, S.copy(n, t), n, s) : H.S4}:
  P.lanes(~H.S4, ~(h => m => H.sip.block(~c, h, m)), count(n), t, 0, n, lim, hu, fit, X.from_zero(n, count(n), 2, X.twice(n)), s)

def hash(~c: Nat, ~d: Nat, +t: A.Tree<U32>, +n: U32, +k0: H.W64, +k1: H.W64, +lim: Nat,
    +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v64(H.sip.hash(~c, ~d, B.bytes(n, t), k0, k1)) == H.v64(H.sip.hash(~c, ~d, B.bytes(n, S.copy(n, t)), k0, k1)) : H.W64}:
  +u = S.copy(n, t)
  +a = init(k0, k1)
  +s = state(~c, t, n, a)
  +v = state(~c, u, n, a)
  %Equal.sym(Bytes.Bytes & H.W64, H.sip.hash(~c, ~d, B.bytes(n, t), k0, k1), (B.bytes(n, t), finish(~c, ~d, t, n, s)), native(~c, ~d, t, n, k0, k1)) :
    {H.v64(_) == H.v64(H.sip.hash(~c, ~d, B.bytes(n, u), k0, k1)) : H.W64}
  %Equal.sym(Bytes.Bytes & H.W64, H.sip.hash(~c, ~d, B.bytes(n, u), k0, k1), (B.bytes(n, u), finish(~c, ~d, u, n, v)), native(~c, ~d, u, n, k0, k1)) :
    {finish(~c, ~d, t, n, s) == H.v64(_) : H.W64}
  %state_same(~c, t, n, a, lim, hu, fit) : {finish(~c, ~d, t, n, s) == finish(~c, ~d, u, n, _) : H.W64}
  Equal.cong(H.W64, H.W64, m => H.sip.end(~d, H.sip.block(~c, s, m)), E.kept(t, n), E.kept(u, n), E.sip(t, n, lim, hu, fit))
