import Base
import bend-kit-bytes@0.4.6.0/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/hub-proof.bend as Hub
import ../bytes/find-proof.bend as Block
import ../bytes/search-proof.bend as Search

def from_found(r: Maybe<&2, Nat>) -> Maybe<&2, U32>:
  match r:
    case None{}: None{}
    case Some{i}: Some{U32.from_nat(i)}

def recover(r: Maybe<&2, U32>) -> {r == from_found(Search.position(r)) : Maybe<&2, U32>}:
  match r:
    case None{}: {==}
    case Some{+i}:
      Equal.cong(U32, Maybe<&2, U32>, j => Some{j}, i, U32.from_nat(U32.to_nat(i)),
        Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, L.u32_from_to_nat(i)))

def keep_result(+n: U32, +t: Tree.Tree<U32>, +m: Maybe<&2, U32>, +needle: String,
    e: {Search.position(m) == Search.seek(B.to_string(B.Bytes{n, Tree.reify(U32, t)}), needle, 0n) : Maybe<&2, Nat>}) ->
    {(B.Bytes{n, Tree.reify(U32, t)}, m) == (B.Bytes{n, Tree.reify(U32, t)}, from_found(Search.seek(B.to_string(B.Bytes{n, Tree.reify(U32, t)}), needle, 0n))) : B.Bytes & Maybe<&2, U32>}:
  %e : {(B.Bytes{n, Tree.reify(U32, t)}, m) == (B.Bytes{n, Tree.reify(U32, t)}, from_found(_)) : B.Bytes & Maybe<&2, U32>}
  Equal.cong(Maybe<&2, U32>, B.Bytes & Maybe<&2, U32>, h => (B.Bytes{n, Tree.reify(U32, t)}, h), m, from_found(Search.position(m)), recover(m))

def find(+n: U32, +t: Tree.Tree<U32>, +needle: String, +bound: Nat,
    +canonical: {Local.canonical.go(Local.depth(Local.words(n)), Tree.reify(U32, t), n) == True{} : Bool},
    +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)), nf: N.lt(String.length(needle), bound)) ->
    {B.find(B.Bytes{n, Tree.reify(U32, t)}, needle) ==
      (B.Bytes{n, Tree.reify(U32, t)}, from_found(Search.seek(B.to_string(B.Bytes{n, Tree.reify(U32, t)}), needle, 0n))) : B.Bytes & Maybe<&2, U32>}:
  -buf : B.Bytes = B.Bytes{n, Tree.reify(U32, t)}
  +m = Hub.find_from_tree(n, t, needle, 0)
  +e = Hub.find_from_bridge(n, t, needle, 0)
  +linked = Search.seek_linked_tree(n, t, needle, 0, canonical, bound, room, wide, nf)
  +pos : {Search.position(m) == Search.seek(B.to_string(buf), needle, 0n) : Maybe<&2, Nat>} =
    (%e : {Search.result(_) == Search.seek(B.to_string(buf), needle, 0n) : Maybe<&2, Nat>}; linked)
  %Equal.sym(B.Bytes & Maybe<&2, U32>, B.find(buf, needle), (buf, m), Block.find_bridge(n, t, needle)) :
    {_ == (buf, from_found(Search.seek(B.to_string(buf), needle, 0n))) : B.Bytes & Maybe<&2, U32>}
  keep_result(n, t, m, needle, pos)
