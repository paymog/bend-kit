import Base
import ./hpack.bend as Hp
import ./hpack-cursor-proof.bend as Cursor
import ./hpack-integer-tail-round.bend as Tail
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def at(+t: Tree.Tree<U32>, +len: U32, +i: U32) -> Hp.Cursor:
  Hp.Cursor{Bytes.Bytes{len, Tree.reify(U32, t)}, i, len}

def take.octet(+t: Tree.Tree<U32>, +len: U32, +i: U32, +w: U32, valid: {U32.is_lt(i, len) == True{} : Bool}, peek: {Packed.peek(t, i) == w : U32}) ->
    {Hp.take(at(t, len, i)) == Some{(at(t, len, U32.add(i, 1)), w)} : Maybe<&1, Hp.Cursor & U32>}:
  %peek : {Hp.take(at(t, len, i)) == Some{(at(t, len, U32.add(i, 1)), _)} : Maybe<&1, Hp.Cursor & U32>}
  Cursor.take(t, i, len, valid)

def next.inside(+i: U32, +len: U32, +n: Nat, fit: MNat.le(1n+Nat.add(n, U32.to_nat(i)), U32.to_nat(len))) -> MNat.lt(U32.to_nat(i), U32.to_nat(len)):
  MNat.lt_of_succ_le(U32.to_nat(i), U32.to_nat(len),
    MNat.le_trans(1n+U32.to_nat(i), 1n+Nat.add(n, U32.to_nat(i)), U32.to_nat(len),
      MNat.succ_le_succ(U32.to_nat(i), Nat.add(n, U32.to_nat(i)), MNat.le_add_left(U32.to_nat(i), n)), fit))

def next.fit(+i: U32, +len: U32, +n: Nat, fit: MNat.le(1n+Nat.add(n, U32.to_nat(i)), U32.to_nat(len)),
    advance: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) -> MNat.le(Nat.add(n, U32.to_nat(U32.add(i, 1))), U32.to_nat(len)):
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), advance) : MNat.le(Nat.add(n, _), U32.to_nat(len))
  %Equal.sym(Nat, Nat.add(n, 1n+U32.to_nat(i)), 1n+Nat.add(n, U32.to_nat(i)), MNat.add_succ(n, U32.to_nat(i))) : MNat.le(_, U32.to_nat(len))
  fit

def inside(+i: U32, +len: U32, ok: MNat.lt(U32.to_nat(i), U32.to_nat(len))) -> {U32.is_lt(i, len) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(i, len), Nat.is_lt(U32.to_nat(i), U32.to_nat(len)), Lemmas.u32_is_lt_nat(i, len)) : {_ == True{} : Bool}
  ok

def inc(+i: U32, +len: U32, +lim: Nat, lt: MNat.lt(U32.to_nat(i), U32.to_nat(len)), bound: MNat.lt(U32.to_nat(len), lim), width: MNat.le(lim, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+U32.to_nat(i), lim, Lemmas.pow2(32n),
    MNat.lt_of_le_of_lt(1n+U32.to_nat(i), U32.to_nat(len), lim, MNat.succ_le_of_lt(U32.to_nat(i), U32.to_nat(len), lt), bound), width))

def reads(+s: String, +t: Tree.Tree<U32>, +len: U32, +i: U32, +lim: Nat, +bound: MNat.lt(U32.to_nat(len), lim), +width: MNat.le(lim, Lemmas.pow2(32n)),
    +fit: MNat.le(Nat.add(String.length(s), U32.to_nat(i)), U32.to_nat(len)), input: Packed.Reads(s, t, i)) ->
    Tail.Reads(s, at(t, len, i), at(t, len, Packed.advance(String.length(s), i))):
  match s:
    case SNil{}: {==}
    case SCon{Chr{+w}, +tail}:
      (head, rest) = input
      +n = String.length(tail)
      +ok = next.inside(i, len, n, fit)
      (at(t, len, U32.add(i, 1)), (take.octet(t, len, i, w, inside(i, len, ok), head),
        reads(tail, t, len, U32.add(i, 1), lim, bound, width, next.fit(i, len, n, fit, inc(i, len, lim, ok, bound, width)), rest)))

def split.head(+a: String, +b: String, +t: Tree.Tree<U32>, +i: U32, +w: U32, head: {Packed.peek(t, i) == w : U32},
    pair: Packed.Reads(a, t, U32.add(i, 1)) & Packed.Reads(b, t, Packed.advance(String.length(a), U32.add(i, 1)))) ->
    Packed.Reads(SCon{Chr{w}, a}, t, i) & Packed.Reads(b, t, Packed.advance(1n+String.length(a), i)):
  (left, right) = pair
  ((head, left), right)

def split(+a: String, +b: String, +t: Tree.Tree<U32>, +i: U32, all: Packed.Reads(a ++ b, t, i)) ->
    Packed.Reads(a, t, i) & Packed.Reads(b, t, Packed.advance(String.length(a), i)):
  match a:
    case SNil{}:
      (Unit{}, all)
    case SCon{Chr{+w}, +tail}:
      (head, rest) = all
      split.head(tail, b, t, i, w, head, split(tail, b, t, U32.add(i, 1), rest))
