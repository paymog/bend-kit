import Base
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/search-proof.bend as Search
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../bytes/hub-proof.bend as Hub
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

# The list view walks only the public byte contents, never the padding.
def octets(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, t}:
      Con{c, octets(t)}

def byte_view(b: Bytes.Bytes) -> List<&2, U32>:
  octets(Bytes.to_string(b))

def cursor_view(c: Bytes.Cursor) -> List<&2, U32>:
  Bytes.Cursor{b, pos, start, end} = c
  List.drop(&2, U32, List.take(&2, U32, byte_view(b), U32.to_nat(end)), U32.to_nat(pos))

def buf(+n: U32, +t: Tree.Tree<U32>) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, t)}

def canonical(b: Bytes.Bytes) -> Bool:
  Bytes.Bytes{n, a} = b
  Local.canonical(Local.Bytes{n, a})

def Canon(+n: U32, +t: Tree.Tree<U32>) -> Data:
  {canonical(buf(n, t)) == True{} : Bool}

def Bounded(+n: U32, +limit: Nat) -> Data:
  MNat.lt(Nat.add(U32.to_nat(n), 3n), limit)

def shape(+n: U32, +t: Tree.Tree<U32>, c: Canon(n, t)) -> Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)):
  +d = Local.depth(Local.words(n))
  Reverse.shape_of_canon(d, t, n, MBool.eq_true_of_and_right(U32.is_le(n, 4294967292), Local.canonical.go(d, Tree.reify(U32, t), n), c))

def text(+n: U32, +t: Tree.Tree<U32>) -> String:
  Bytes.to_string(buf(n, t))

def visible.shape(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {text(n, t) == Search.visible(n, t) : String}:
  Equal.trans(String, text(n, t), Packed.to_string(n, t), Search.visible(n, t), Hub.to_string.tree(n, t),
    Reverse.to_string_take(Local.depth(Local.words(n)), t, n, sh, Reverse.depth_of(n, limit, b, wide), Reverse.cap_of(n, limit, b, wide), Lemmas.u32_to_nat_lt(n)))

def length.shape(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)) & Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(text(n, t)) == U32.to_nat(n) : Nat}:
  (a, z) = sh
  %Equal.sym(String, text(n, t), Search.visible(n, t), visible.shape(n, t, limit, a, b, wide)) : {String.length(_) == U32.to_nat(n) : Nat}
  Search.visible_len(n, t, z, limit, b, wide)

def length(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, +c: Canon(n, t), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {String.length(text(n, t)) == U32.to_nat(n) : Nat}:
  length.shape(n, t, limit, Bound.shape_copy(Local.depth(Local.words(n)), Packed.as_bits(t), shape(n, t, c)), b, wide)

def octet.shape(+n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)) & Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Packed.peek(t, i) == Model.byte_at(text(n, t), U32.to_nat(i)) : U32}:
  (a, z) = sh
  %Equal.sym(String, text(n, t), Search.visible(n, t), visible.shape(n, t, limit, a, b, wide)) : {Packed.peek(t, i) == Model.byte_at(_, U32.to_nat(i)) : U32}
  Search.index(n, t, i, z, limit, b, wide, inside)

def octet(+n: U32, +t: Tree.Tree<U32>, +i: U32, +limit: Nat, +c: Canon(n, t), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n)), inside: MNat.lt(U32.to_nat(i), U32.to_nat(n))) ->
    {Packed.peek(t, i) == Model.byte_at(text(n, t), U32.to_nat(i)) : U32}:
  octet.shape(n, t, i, limit, Bound.shape_copy(Local.depth(Local.words(n)), Packed.as_bits(t), shape(n, t, c)), b, wide, inside)

def octets.length(s: String) -> {List.length(&2, U32, octets(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, +t}:
      %octets.length(t) : {1n+List.length(&2, U32, octets(t)) == 1n+_ : Nat}
      {==}

def octets.take(k: Nat, +s: String) -> {octets(Model.take_s(k, s)) == List.take(&2, U32, octets(s), k) : List<&2, U32>}:
  match k s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+ +p SCon{Chr{+c}, +t}:
      %octets.take(p, t) : {Con{c, octets(Model.take_s(p, t))} == Con{c, _} : List<&2, U32>}
      {==}

def octets.drop(k: Nat, +s: String) -> {octets(Lane.drop_s(k, s)) == List.drop(&2, U32, octets(s), k) : List<&2, U32>}:
  match k s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{c}, t}:
      {==}
    case 1n+p SNil{}:
      {==}
    case 1n+p SCon{Chr{c}, t}:
      octets.drop(p, t)

def text.slice(+n: U32, +t: Tree.Tree<U32>, +at: U32, +k: U32, +limit: Nat, c: Canon(n, t), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.snd(Bytes.slice(buf(n, t), at, k))) == String.take(String.drop(text(n, t), U32.to_nat(at)), U32.to_nat(k)) : String}:
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(buf(n, t), at, k), (buf(n, t), buf(Slice.slice_count(at, k, n), Slice.slice_tree(at, k, n, t))), Hub.slice_bridge(n, t, at, k)) :
    {Bytes.to_string(Bytes.snd(_)) == String.take(String.drop(text(n, t), U32.to_nat(at)), U32.to_nat(k)) : String}
  Hub.slice.string(n, t, at, k, c, limit, b, wide)

def octets.window(+s: String, +at: Nat, +k: Nat) ->
    {octets(String.take(String.drop(s, at), k)) == List.take(&2, U32, List.drop(&2, U32, octets(s), at), k) : List<&2, U32>}:
  %Equal.sym(String, String.take(String.drop(s, at), k), Model.take_s(k, Lane.drop_s(at, s)), Slice.window_bridge(s, at, k)) :
    {octets(_) == List.take(&2, U32, List.drop(&2, U32, octets(s), at), k) : List<&2, U32>}
  %octets.drop(at, s) : {octets(Model.take_s(k, Lane.drop_s(at, s))) == List.take(&2, U32, _, k) : List<&2, U32>}
  octets.take(k, Lane.drop_s(at, s))

def slice(+n: U32, +t: Tree.Tree<U32>, +at: U32, +k: U32, +limit: Nat, c: Canon(n, t), +b: Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {byte_view(Bytes.snd(Bytes.slice(buf(n, t), at, k))) == List.take(&2, U32, List.drop(&2, U32, byte_view(buf(n, t)), U32.to_nat(at)), U32.to_nat(k)) : List<&2, U32>}:
  %Equal.sym(String, Bytes.to_string(Bytes.snd(Bytes.slice(buf(n, t), at, k))), String.take(String.drop(text(n, t), U32.to_nat(at)), U32.to_nat(k)), text.slice(n, t, at, k, limit, c, b, wide)) :
    {octets(_) == List.take(&2, U32, List.drop(&2, U32, byte_view(buf(n, t)), U32.to_nat(at)), U32.to_nat(k)) : List<&2, U32>}
  octets.window(text(n, t), U32.to_nat(at), U32.to_nat(k))
