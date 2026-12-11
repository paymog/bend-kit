import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-fold-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-bytewise-proof.bend as B
import ./prefix-pair-tail-proof.bend as E
import ../lemmas/array.bend as A
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def i0(+n: U32) -> U32:
  U32.shln(U32.shrn(n, 5n), 3n)

def initial_count(+n: U32) -> Nat:
  U32.to_nat(U32.shln(U32.shrn(n, 5n), 2n))

def after_count(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(U32.and(n, 31), 3n))

def init(+seed: H.W64) -> H.V64:
  H.V64{H.W64.add(seed, H.W64{1625958382, 2915087830}), H.W64.add(seed, H.x64.P2()), seed, H.W64.add(seed, H.W64{1640531534, 2048144761})}

def merged(v: H.V64) -> H.W64:
  H.V64{+a, +b, +c, +d} = v
  +h = H.W64.add(H.W64.add(H.W64.rotl(1n, 31n, a), H.W64.rotl(7n, 25n, b)), H.W64.add(H.W64.rotl(12n, 20n, c), H.W64.rotl(18n, 14n, d)))
  H.x64.fold(H.x64.fold(H.x64.fold(H.x64.fold(h, a), b), c), d)

def merge(+t: A.Tree<U32>, v: H.V64) -> {H.x64.merge((W.arr(t), v)) == (W.arr(t), merged(v)) : Array<U32> & H.W64}:
  match v:
    case H.V64{a, b, c, d}: {==}

def start(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: H.W64) -> H.W64:
  match big:
    case False{}: H.W64.add(seed, H.x64.P5())
    case True{}: merged(W.lanes(~H.V64, ~H.x64.lane, initial_count(n), t, 0, init(seed)))

def native_start(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: H.W64) ->
    {H.x64.start(big, n, seed, W.arr(t)) == (W.arr(t), start(big, t, n, seed)) : Array<U32> & H.W64}:
  match big:
    case False{}: {==}
    case True{}:
      +c = initial_count(n)
      +v = W.lanes(~H.V64, ~H.x64.lane, c, t, 0, init(seed))
      %Equal.sym(Array<U32> & H.V64, H.dfrom(~H.V64, ~H.x64.lane, c, W.arr(t), 0, init(seed)), (W.arr(t), v), W.dfrom(~H.V64, ~H.x64.lane, c, t, 0, init(seed))) :
        {H.x64.merge(_) == (W.arr(t), merged(v)) : Array<U32> & H.W64}
      merge(t, v)

def start_same(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: H.W64, +lim: Nat, hu: N.le(lim, L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), range: P.Range(n, 0, initial_count(n), 2)) ->
    {start(big, t, n, seed) == start(big, S.copy(n, t), n, seed) : H.W64}:
  match big:
    case False{}: {==}
    case True{}:
      +c = initial_count(n)
      +s = init(seed)
      Equal.cong(H.V64, H.W64, merged, W.lanes(~H.V64, ~H.x64.lane, c, t, 0, s), W.lanes(~H.V64, ~H.x64.lane, c, S.copy(n, t), 0, s),
        P.lanes(~H.V64, ~H.x64.lane, c, t, 0, n, lim, hu, fit, range, s))

def tail_state(+t: A.Tree<U32>, +n: U32, h: H.W64) -> H.W64:
  H.x64.bytes(E.four(n), U32.to_nat(E.small(n)), h, W.lane(t, E.idx(n)))

def result(+t: A.Tree<U32>, +n: U32, +h: H.W64) -> H.W64:
  H.x64.aval(tail_state(t, n, W.lanes(~H.W64, ~H.x64.word, after_count(n), t, i0(n), H.W64.add(h, H.W64{0, n}))))

def native_tail(+t: A.Tree<U32>, +n: U32, +acc: H.W64) ->
    {H.x64.rest(n, (W.arr(t), acc)) == (B.bytes(n, t), H.x64.aval(tail_state(t, n, acc))) : Bytes.Bytes & H.W64}:
  +i = E.idx(n)
  %Equal.sym(Array<U32> & H.W64, H.get2(W.arr(t), i), (W.arr(t), W.lane(t, i)), W.get2(t, i)) :
    {H.x64.tail(n, acc, _) == (B.bytes(n, t), H.x64.aval(tail_state(t, n, acc))) : Bytes.Bytes & H.W64}
  {==}

def native(+t: A.Tree<U32>, +n: U32, +seed: H.W64) ->
    {H.xxh64(B.bytes(n, t), seed) == (B.bytes(n, t), result(t, n, start(U32.is_le(32, n), t, n, seed))) : Bytes.Bytes & H.W64}:
  +big = U32.is_le(32, n)
  +h = start(big, t, n, seed)
  %Equal.sym(Array<U32> & H.W64, H.x64.start(big, n, seed, W.arr(t)), (W.arr(t), h), native_start(big, t, n, seed)) :
    {H.x64.mid(n, _) == (B.bytes(n, t), result(t, n, h)) : Bytes.Bytes & H.W64}
  +c = after_count(n)
  +j = i0(n)
  +acc = W.lanes(~H.W64, ~H.x64.word, c, t, j, H.W64.add(h, H.W64{0, n}))
  %Equal.sym(Array<U32> & H.W64, H.dfrom(~H.W64, ~H.x64.word, c, W.arr(t), j, H.W64.add(h, H.W64{0, n})), (W.arr(t), acc), W.dfrom(~H.W64, ~H.x64.word, c, t, j, H.W64.add(h, H.W64{0, n}))) :
    {H.x64.rest(n, _) == (B.bytes(n, t), H.x64.aval(tail_state(t, n, acc))) : Bytes.Bytes & H.W64}
  native_tail(t, n, acc)

def result_same(+t: A.Tree<U32>, +n: U32, +h: H.W64, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), range: P.Range(n, i0(n), after_count(n), 2)) ->
    {result(t, n, h) == result(S.copy(n, t), n, h) : H.W64}:
  +u = S.copy(n, t)
  +a = W.lanes(~H.W64, ~H.x64.word, after_count(n), t, i0(n), H.W64.add(h, H.W64{0, n}))
  %P.lanes(~H.W64, ~H.x64.word, after_count(n), t, i0(n), n, lim, hu, fit, range, H.W64.add(h, H.W64{0, n})) :
    {H.x64.aval(tail_state(t, n, a)) == H.x64.aval(tail_state(u, n, _)) : H.W64}
  Equal.cong(H.W64, H.W64, H.x64.aval, tail_state(t, n, a), tail_state(u, n, a), E.xx(t, n, a, lim, hu, fit))

def compose(+t: A.Tree<U32>, +n: U32, +seed: H.W64, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    ranges: P.Range(n, 0, initial_count(n), 2) & P.Range(n, i0(n), after_count(n), 2)) ->
    {H.v64(H.xxh64(B.bytes(n, t), seed)) == H.v64(H.xxh64(B.bytes(n, S.copy(n, t)), seed)) : H.W64}:
  (first, after) = ranges
  +u = S.copy(n, t)
  +b = U32.is_le(32, n)
  +a = start(b, t, n, seed)
  +z = start(b, u, n, seed)
  %Equal.sym(Bytes.Bytes & H.W64, H.xxh64(B.bytes(n, t), seed), (B.bytes(n, t), result(t, n, a)), native(t, n, seed)) :
    {H.v64(_) == H.v64(H.xxh64(B.bytes(n, u), seed)) : H.W64}
  %Equal.sym(Bytes.Bytes & H.W64, H.xxh64(B.bytes(n, u), seed), (B.bytes(n, u), result(u, n, z)), native(u, n, seed)) :
    {result(t, n, a) == H.v64(_) : H.W64}
  %start_same(b, t, n, seed, lim, hu, fit, first) : {result(t, n, a) == result(u, n, _) : H.W64}
  result_same(t, n, a, lim, hu, fit, after)

def hash(+t: A.Tree<U32>, +n: U32, +seed: H.W64, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v64(H.xxh64(B.bytes(n, t), seed)) == H.v64(H.xxh64(B.bytes(n, S.copy(n, t)), seed)) : H.W64}:
  compose(t, n, seed, lim, hu, fit, X.xx64_bounds(n, lim, hu, fit))
