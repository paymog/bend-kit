import Base
import ./header-proof.bend as H
import ./header-relocate-proof.bend as Rel
import ./name-read-proof.bend as Name
import ../bytes/append-proof.bend as Packed
import ../bytes/decimal-proof.bend as D
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.4.6.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Nonzero(f: Nat, +t: Tree.Tree<U32>, +i: U32) -> Type:
  match f:
    case 0n: Unit
    case 1n+k: {U32.is_eq(Packed.peek(t, i), 0) == False{} : Bool} & Nonzero(k, t, U32.add(i, 1))

def some_none(+i: U32, h: {Some{i} == None{} : Maybe<&2, U32>}) -> Empty:
  D.false_true(Equal.cong(Maybe<&2, U32>, Bool, Maybe.is_none(&2, U32), Some{i}, None{}, h))

def and_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def nul(+t: Tree.Tree<U32>, +i: U32) -> {Hub.find_match("\u{0}", t, i) == U32.is_eq(Packed.peek(t, i), 0) : Bool}:
  and_true(U32.is_eq(Packed.peek(t, i), 0))

def tag(+t: Tree.Tree<U32>, +i: U32, no: {Hub.find_match("\u{0}", t, i) == False{} : Bool}) -> {U32.is_eq(Packed.peek(t, i), 0) == False{} : Bool}:
  %nul(t, i) : {_ == False{} : Bool}
  no

def no_hits(f: Nat, hit: Bool, +t: Tree.Tree<U32>, +i: U32,
    at: {Hub.find_match("\u{0}", t, i) == hit : Bool}, miss: {Hub.find_index(f, hit, t, "\u{0}", i, True{}) == None{} : Maybe<&2, U32>}) -> Nonzero(1n+f, t, i):
  match f hit:
    case _ True{}: Empty.absurd(Nonzero(1n+f, t, i), some_none(i, miss))
    case 0n False{}: (tag(t, i, at), Unit{})
    case 1n+ +k False{}:
      +j = U32.add(i, 1)
      (tag(t, i, at), no_hits(k, Hub.find_match("\u{0}", t, j), t, j, {==}, miss))

def no_negative(+u: U32) -> {U32.is_lt(u, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(u, 0), Nat.is_lt(U32.to_nat(u), 0n), L.u32_is_lt_nat(u, 0)) : {_ == False{} : Bool}
  N.not_lt_of_le(0n, U32.to_nat(u), N.zero_le(U32.to_nat(u)))

def second(r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, U32>:
  (b, m) = r
  m

def missing_second(+len: U32, +t: Tree.Tree<U32>, +m: Maybe<&2, U32>,
    e: {(Bytes.Bytes{len, Tree.reify(U32, t)}, m) == (Bytes.Bytes{len, Tree.reify(U32, t)}, None{}) : Bytes.Bytes & Maybe<&2, U32>}) -> {m == None{} : Maybe<&2, U32>}:
  Equal.cong(Bytes.Bytes & Maybe<&2, U32>, Maybe<&2, U32>, second, (Bytes.Bytes{len, Tree.reify(U32, t)}, m), (Bytes.Bytes{len, Tree.reify(U32, t)}, None{}), e)

def unclipped(+len: U32, +t: Tree.Tree<U32>, inside: N.le(1n, U32.to_nat(len)), eq: {Hub.find_from_tree(len, t, "\u{0}", 0) == None{} : Maybe<&2, U32>}) ->
    {Hub.find_index(U32.to_nat(U32.sub(len, 1)), Hub.find_match("\u{0}", t, 0), t, "\u{0}", 0, True{}) == None{} : Maybe<&2, U32>}:
  +last = U32.sub(len, 1)
  +n = U32.to_nat(len)
  +ge : {U32.is_lt(len, 1) == False{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(len, 1), Nat.is_lt(n, 1n), L.u32_is_lt_nat(len, 1)) : {_ == False{} : Bool}; N.not_lt_of_le(1n, n, inside))
  +minus : {U32.sub(last, 0) == last : U32} = L.u32_to_nat_inj(U32.sub(last, 0), last, Equal.trans(Nat, U32.to_nat(U32.sub(last, 0)), Nat.sub(U32.to_nat(last), 0n), U32.to_nat(last), L.u32_sub_nat(last, 0, N.zero_le(U32.to_nat(last))), N.sub_zero(U32.to_nat(last))))
  %minus : {Hub.find_index(U32.to_nat(_), Hub.find_match("\u{0}", t, 0), t, "\u{0}", 0, True{}) == None{} : Maybe<&2, U32>}
  %no_negative(last) : {Hub.find_tree_at(_, len, t, "\u{0}", 0, U32.sub(last, 0), True{}) == None{} : Maybe<&2, U32>}
  %ge : {Hub.find_tree_at(Bool.or(_, U32.is_lt(last, 0)), len, t, "\u{0}", 0, U32.sub(last, 0), True{}) == None{} : Maybe<&2, U32>}
  eq

def find_miss(+len: U32, +t: Tree.Tree<U32>, +inside: N.le(1n, U32.to_nat(len)),
    no: {Bytes.find(Bytes.Bytes{len, Tree.reify(U32, t)}, "\u{0}") == (Bytes.Bytes{len, Tree.reify(U32, t)}, None{}) : Bytes.Bytes & Maybe<&2, U32>}) -> Nonzero(U32.to_nat(len), t, 0):
  +last = U32.sub(len, 1)
  +f = U32.to_nat(last)
  +n = U32.to_nat(len)
  +raw = Hub.find_from_tree(len, t, "\u{0}", 0)
  eq : {raw == None{} : Maybe<&2, U32>} =
    missing_second(len, t, raw, Equal.trans(Bytes.Bytes & Maybe<&2, U32>, (Bytes.Bytes{len, Tree.reify(U32, t)}, raw), Bytes.find(Bytes.Bytes{len, Tree.reify(U32, t)}, "\u{0}"), (Bytes.Bytes{len, Tree.reify(U32, t)}, None{}),
      Equal.sym(Bytes.Bytes & Maybe<&2, U32>, Bytes.find(Bytes.Bytes{len, Tree.reify(U32, t)}, "\u{0}"), (Bytes.Bytes{len, Tree.reify(U32, t)}, raw), Block.find_bridge(len, t, "\u{0}")), no))
  %L.u32_sub_prefix(len, 1, n, inside, {==}) : Nonzero(_, t, 0)
  no_hits(f, Hub.find_match("\u{0}", t, 0), t, 0, {==}, unclipped(len, t, inside, eq))

def observations(f: Nat, +t: Tree.Tree<U32>, +i: U32) -> List<&2, U32>:
  match f:
    case 0n: Nil{}
    case 1n+k: Packed.peek(t, i) <> observations(k, t, U32.add(i, 1))

def observation_count(f: Nat, +t: Tree.Tree<U32>, +i: U32) -> {H.span.len(observations(f, t, i)) == f : Nat}:
  match f:
    case 0n: {==}
    case 1n+ +k:
      Equal.cong(Nat, Nat, x => 1n+x, H.span.len(observations(k, t, U32.add(i, 1))), k, observation_count(k, t, U32.add(i, 1)))

def named(f: Nat, +s: Tree.Tree<U32>, +a: Tree.Tree<U32>, +i: U32, +p: U32, no: Nonzero(f, s, i), same: Rel.BytesAt(f, s, a, i, p)) ->
    Name.NameBytes(observations(f, s, i), a, p):
  match f:
    case 0n: Unit{}
    case 1n+ +k:
      (nz, rest) = no
      (here, next) = same
      (Equal.sym(U32, Packed.peek(s, i), Packed.peek(a, p), here), nz, named(k, s, a, U32.add(i, 1), U32.add(p, 1), rest, next))
