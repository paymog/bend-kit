import Base
import ./header-proof.bend as Header
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def byte.next(+j: U32, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), end: MNat.lt(1n+U32.to_nat(j), limit)) ->
  {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat}:
  Packed.add_one_nat(j, MNat.lt_of_lt_of_le(1n+U32.to_nat(j), limit, Lemmas.pow2(32n), end, hu))

def put.shape(+d: Nat, +t: Tree.Tree<U32>, +i: U32, +v: U32, shape: Bound.shape(d, Packed.as_bits(t))) ->
  Bound.shape(d, Packed.as_bits(Packed.poke(t, i, v))):
  +k = U32.shrn(i, 2n)
  +w = Tree.read(U32, t, k)
  +s = Bytes.shift(i)
  Packed.set_shape(d, t, k, U32.or(U32.and(w, U32.xor(U32.shln(255, s), 4294967295)), U32.shln(Bytes.b8(v), s)), shape)

def span.next(+i: U32, +j: U32, +n: Nat, +limit: Nat,
  ej: {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat},
  order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), end: MNat.lt(1n+Nat.add(n, U32.to_nat(j)), limit)) ->
  MNat.lt(U32.to_nat(i), U32.to_nat(U32.add(j, 1))) & MNat.lt(Nat.add(n, U32.to_nat(U32.add(j, 1))), limit):
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +j1 = U32.add(j, 1)
  %Equal.sym(Nat, U32.to_nat(j1), 1n+b, ej) : (MNat.lt(a, _) & MNat.lt(Nat.add(n, _), limit))
  (MNat.lt_trans(a, b, 1n+b, order, MNat.lt_succ_self(b)),
    (%Equal.sym(Nat, Nat.add(n, 1n+b), 1n+Nat.add(n, b), MNat.add_succ(n, b)) : MNat.lt(_, limit); end))

def span.put.head(+t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32, +c: U32,
  sh: Bound.shape(d, Packed.as_bits(t)), hd: MNat.lt(d, 32n), hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)),
  +order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), end: MNat.lt(U32.to_nat(j), limit),
  head: {Packed.peek(t, j) == c : U32}) -> {Packed.peek(Packed.poke(t, i, v), j) == c : U32}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +bc = MNat.lt_of_lt_of_le(b, limit, cap, end, hl)
  +ac = MNat.lt_trans(a, b, cap, order, bc)
  apart = Packed.byte_apart_bounded(d, t, i, j, sh, hd, ac, bc, e => Packed.u32_ne_gt(j, i, order, Equal.sym(U32, i, j, e)))
  Equal.trans(U32, Packed.peek(Packed.poke(t, i, v), j), Packed.peek(t, j), c, Packed.poke_other(t, i, j, v, apart), head)

def span.byte.next(+j: U32, +n: Nat, +limit: Nat, hu: MNat.le(limit, Lemmas.pow2(32n)), end: MNat.lt(1n+Nat.add(n, U32.to_nat(j)), limit)) ->
  {U32.to_nat(U32.add(j, 1)) == 1n+U32.to_nat(j) : Nat}:
  +b = U32.to_nat(j)
  byte.next(j, limit, hu, MNat.lt_of_le_of_lt(1n+b, 1n+Nat.add(n, b), limit, MNat.succ_le_succ(b, Nat.add(n, b), Packed.le_add_left(b, n)), end))

def span.with(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +limit: Nat, +i: U32, +j: U32, +v: U32,
  bounds: MNat.lt(U32.to_nat(i), U32.to_nat(j)) & MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit),
  go: MNat.lt(U32.to_nat(i), U32.to_nat(j)) -> MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit) -> Header.ReadSpan(xs, Packed.poke(t, i, v), j)) ->
  Header.ReadSpan(xs, Packed.poke(t, i, v), j):
  (order, end) = bounds
  go(order, end)

def span.descend(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
  sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 32n),
  +hl: MNat.le(limit, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)),
  +order: MNat.lt(U32.to_nat(i), U32.to_nat(j)), +end: MNat.lt(Nat.add(Header.span.len(xs), U32.to_nat(j)), limit),
  old: Header.ReadSpan(xs, t, j)) -> Header.ReadSpan(xs, Packed.poke(t, i, v), j):
  match xs sh old:
    case Nil{} _ _:
      Unit{}
    case +c <> +cs Tuple{s1, s2} Tuple{head, rest}:
      +n = Header.span.len(cs)
      +b = U32.to_nat(j)
      +bj = MNat.lt_of_le_of_lt(b, Nat.add(1n+n, b), limit, Packed.le_add_left(b, 1n+n), end)
      (span.put.head(t, d, limit, i, j, v, c, s1, hd, hl, order, bj, head),
        span.with(cs, t, limit, i, U32.add(j, 1), v, span.next(i, j, n, limit, span.byte.next(j, n, limit, hu, end), order, end),
          later => next => span.descend(cs, t, d, limit, i, U32.add(j, 1), v, Bound.shape_copy(d, Packed.as_bits(t), s2), hd, hl, hu, later, next, rest)))

