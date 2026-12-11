import Base
import ./hash.bend as H
import ./fold-proof.bend as W
import ./slice-prefix-proof.bend as S
import ./prefix-fold-proof.bend as P
import ./prefix-layout-proof.bend as X
import ./prefix-bytewise-proof.bend as B
import ../lemmas/array.bend as A
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def i0(+n: U32) -> U32:
  U32.shln(U32.shrn(n, 4n), 2n)

def after_count(+n: U32) -> Nat:
  U32.to_nat(U32.shrn(U32.and(n, 15), 2n))

def init(+seed: U32) -> H.V4:
  H.V4{U32.add(seed, 606290984), U32.add(seed, 2246822519), seed, U32.add(seed, 1640531535)}

def merged(v: H.V4) -> U32:
  H.V4{a, b, c, d} = v
  (H.rotl32(a, 1n, 31n) + H.rotl32(b, 7n, 25n) + H.rotl32(c, 12n, 20n) + H.rotl32(d, 18n, 14n) : U32)

def merge(+t: A.Tree<U32>, v: H.V4) -> {H.x32.merge((W.arr(t), v)) == (W.arr(t), merged(v)) : Array<U32> & U32}:
  match v:
    case H.V4{a, b, c, d}: {==}

def start(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: U32) -> U32:
  match big:
    case False{}: U32.add(seed, 374761393)
    case True{}: merged(W.words(~H.V4, ~H.x32.lane, U32.to_nat(i0(n)), t, 0, init(seed)))

def native_start(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: U32) ->
    {H.x32.start(big, n, seed, W.arr(t)) == (W.arr(t), start(big, t, n, seed)) : Array<U32> & U32}:
  match big:
    case False{}: {==}
    case True{}:
      +c = U32.to_nat(i0(n))
      +v = W.words(~H.V4, ~H.x32.lane, c, t, 0, init(seed))
      %Equal.sym(Array<U32> & H.V4, H.wfrom(~H.V4, ~H.x32.lane, c, W.arr(t), 0, init(seed)), (W.arr(t), v), W.wfrom(~H.V4, ~H.x32.lane, c, t, 0, init(seed))) :
        {H.x32.merge(_) == (W.arr(t), merged(v)) : Array<U32> & U32}
      merge(t, v)

def start_same(big: Bool, +t: A.Tree<U32>, +n: U32, +seed: U32, +lim: Nat, hu: N.le(lim, L.pow2(32n)),
    fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), range: P.Range(n, 0, U32.to_nat(i0(n)), 1)) ->
    {start(big, t, n, seed) == start(big, S.copy(n, t), n, seed) : U32}:
  match big:
    case False{}: {==}
    case True{}:
      +c = U32.to_nat(i0(n))
      +s = init(seed)
      Equal.cong(H.V4, U32, merged, W.words(~H.V4, ~H.x32.lane, c, t, 0, s), W.words(~H.V4, ~H.x32.lane, c, S.copy(n, t), 0, s),
        P.words(~H.V4, ~H.x32.lane, c, t, 0, n, lim, hu, fit, range, s))

def result(+t: A.Tree<U32>, +n: U32, +h: U32) -> U32:
  H.x32.aval(B.state(~U32, ~H.x32.byte, n, t, W.words(~U32, ~H.x32.word, after_count(n), t, i0(n), U32.add(h, n))))

def native_tail(+t: A.Tree<U32>, +n: U32, +acc: U32) ->
    {H.x32.rest(n, (W.arr(t), acc)) == (B.bytes(n, t), H.x32.aval(B.state(~U32, ~H.x32.byte, n, t, acc))) : Bytes.Bytes & U32}:
  %A.tree_get(U32, t, U32.shrn(n, 2n)) :
    {H.x32.tail(n, acc, _) == (B.bytes(n, t), H.x32.aval(B.state(~U32, ~H.x32.byte, n, t, acc))) : Bytes.Bytes & U32}
  {==}

def native(+t: A.Tree<U32>, +n: U32, +seed: U32) ->
    {H.xxh32(B.bytes(n, t), seed) == (B.bytes(n, t), result(t, n, start(U32.is_le(16, n), t, n, seed))) : Bytes.Bytes & U32}:
  +big = U32.is_le(16, n)
  +h = start(big, t, n, seed)
  %Equal.sym(Array<U32> & U32, H.x32.start(big, n, seed, W.arr(t)), (W.arr(t), h), native_start(big, t, n, seed)) :
    {H.x32.mid(n, _) == (B.bytes(n, t), result(t, n, h)) : Bytes.Bytes & U32}
  +c = after_count(n)
  +j = i0(n)
  +acc = W.words(~U32, ~H.x32.word, c, t, j, U32.add(h, n))
  %Equal.sym(Array<U32> & U32, H.wfrom(~U32, ~H.x32.word, c, W.arr(t), j, U32.add(h, n)), (W.arr(t), acc), W.wfrom(~U32, ~H.x32.word, c, t, j, U32.add(h, n))) :
    {H.x32.rest(n, _) == (B.bytes(n, t), H.x32.aval(B.state(~U32, ~H.x32.byte, n, t, acc))) : Bytes.Bytes & U32}
  native_tail(t, n, acc)

def result_same(+t: A.Tree<U32>, +n: U32, +h: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)),
    +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim), range: P.Range(n, i0(n), after_count(n), 1)) ->
    {result(t, n, h) == result(S.copy(n, t), n, h) : U32}:
  +u = S.copy(n, t)
  +a = W.words(~U32, ~H.x32.word, after_count(n), t, i0(n), U32.add(h, n))
  +b = W.words(~U32, ~H.x32.word, after_count(n), u, i0(n), U32.add(h, n))
  +s = B.state(~U32, ~H.x32.byte, n, t, a)
  +x = B.state(~U32, ~H.x32.byte, n, u, a)
  +y = B.state(~U32, ~H.x32.byte, n, u, b)
  +es = B.tail(~U32, ~H.x32.byte, n, t, a, lim, hu, fit)
  +eb = P.words(~U32, ~H.x32.word, after_count(n), t, i0(n), n, lim, hu, fit, range, U32.add(h, n))
  %Equal.trans(U32, s, x, y, es, Equal.cong(U32, U32, v => B.state(~U32, ~H.x32.byte, n, u, v), a, b, eb)) :
    {H.x32.aval(s) == H.x32.aval(_) : U32}
  {==}

def compose(+t: A.Tree<U32>, +n: U32, +seed: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim),
    ranges: P.Range(n, 0, U32.to_nat(i0(n)), 1) & P.Range(n, i0(n), after_count(n), 1)) ->
    {H.v32(H.xxh32(B.bytes(n, t), seed)) == H.v32(H.xxh32(B.bytes(n, S.copy(n, t)), seed)) : U32}:
  (first, after) = ranges
  +u = S.copy(n, t)
  +b = U32.is_le(16, n)
  +a = start(b, t, n, seed)
  +z = start(b, u, n, seed)
  +x = H.v32(H.xxh32(B.bytes(n, t), seed))
  +y = H.v32(H.xxh32(B.bytes(n, u), seed))
  +ra = result(t, n, a)
  +rz = result(u, n, z)
  +ex = Equal.cong(Bytes.Bytes & U32, U32, H.v32, H.xxh32(B.bytes(n, t), seed), (B.bytes(n, t), ra), native(t, n, seed))
  +ey = Equal.cong(Bytes.Bytes & U32, U32, H.v32, H.xxh32(B.bytes(n, u), seed), (B.bytes(n, u), rz), native(u, n, seed))
  +em = Equal.trans(U32, ra, result(u, n, a), rz, result_same(t, n, a, lim, hu, fit, after),
    Equal.cong(U32, U32, h => result(u, n, h), a, z, start_same(b, t, n, seed, lim, hu, fit, first)))
  Equal.trans(U32, x, ra, y, ex, Equal.trans(U32, ra, rz, y, em, Equal.sym(U32, y, rz, ey)))

def hash(+t: A.Tree<U32>, +n: U32, +seed: U32, +lim: Nat, +hu: N.le(lim, L.pow2(32n)), +fit: N.lt(Nat.add(U32.to_nat(n), 3n), lim)) ->
    {H.v32(H.xxh32(B.bytes(n, t), seed)) == H.v32(H.xxh32(B.bytes(n, S.copy(n, t)), seed)) : U32}:
  compose(t, n, seed, lim, hu, fit, X.bound32(n, lim, hu, fit))
