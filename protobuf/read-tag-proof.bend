import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./field-wire-proof.bend as Field
import ./state-view-proof.bend as S
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W
import ./wire-segment-proof.bend as Segment
import ./wire-cursor-proof.bend as Window
import ./cursor-proof.bend as C

def next(+n: U32, +t: Tree.Tree<U32>, +i: U32, +wire: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)), +before: String, +after: String,
    +some: {W.observe(n, t) == before ++ (wire ++ after) : String}, +start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {U32.to_nat(Packed.advance(String.length(wire), i)) == String.length(before ++ wire) : Nat}:
  Segment.end_index(n, i, before, wire, bound, room, wide, Segment.inside_span(n, t, i, before, wire, after, some, start), start)

def exact(+num: U32, +kind: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +s: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +before: String, +after: String, +bound: Nat, room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    vn: Field.valid(num), vk: {U32.and(kind, 7) == kind : U32},
    obs: {W.observe(n, t) == before ++ (Field.tag(num, kind) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(s), S.reify(a)) ==
      P.decode.step.kind(kind, C.cursor(Window.at(n, t, Packed.advance(String.length(Field.tag(num, kind)), i))), d, S.frames(s), S.reify(a), num) : Result<&2, &1, P.Error, P.DecodeState>}:
  +w = U32.or(U32.shln(num, 3n), kind)
  +j = Packed.advance(String.length(Field.tag(num, kind)), i)
  Field.tag_kind(num, kind, Window.at(n, t, i), Window.at(n, t, j), d, s, a, vn, vk,
    Varint.read32(w, n, t, i, before, after, bound, room, wide, obs, start))

def after_tag(+n: U32, +t: Tree.Tree<U32>, +pre: String, +wire: String, +tail: String,
    e: {W.observe(n, t) == pre ++ (wire ++ tail) : String}) -> {W.observe(n, t) == (pre ++ wire) ++ tail : String}:
  %Equal.sym(String, (pre ++ wire) ++ tail, pre ++ (wire ++ tail), Packed.append_assoc(pre, wire, tail)) : {W.observe(n, t) == _ : String}
  e

def ge_false(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({Cmp.is_ge(EQ{}) == False{} : Bool}, BoolProof.false_ne_true()(h))
    case GT{}: Empty.absurd({Cmp.is_ge(GT{}) == False{} : Bool}, BoolProof.false_ne_true()(h))

def more(+n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +wire: String, +rest: String,
    nonempty: N.lt(0n, String.length(wire)), obs: {W.observe(n, t) == pre ++ (wire ++ rest) : String}, at: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    {U32.is_ge(i, n) == False{} : Bool}:
  +a = U32.to_nat(i)
  +b = String.length(wire)
  +sum = Nat.add(b, a)
  +inside = Segment.inside_span(n, t, i, pre, wire, rest, obs, at)
  +of_word : {U32.is_lt(i, n) == True{} : Bool} =
    %Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(a, U32.to_nat(n)), L.u32_is_lt_nat(i, n)) : {_ == True{} : Bool}
    N.lt_of_lt_of_le(a, sum, U32.to_nat(n), N.add_lt_add_right(0n, b, a, nonempty), inside)
  ge_false(U32.cmp(i, n), of_word)
