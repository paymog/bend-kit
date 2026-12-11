import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V
import ./field-write-proof.bend as Field
import ../bits/field-proof.bend as F
import ./tag-proof.bend as Tag
import ../bytes/bytes.bend as Local
import ../bytes/PROOF.bend as BytesProof
import ../bytes/buffer-model.bend as Buffer
import ../bytes/reverse-proof.bend as Reverse
import bend-mathlib@0.8.0.0/nat.bend as N

# Route a byte write through the existing append model without allocating at runtime.
def add_zero(+n: U32) -> {U32.add(n, 0) == n : U32}:
  match n:
    case U32{+w}:
      Equal.cong(Word(32n), U32, bits => U32{bits}, Word.add(32n, w, Word.zero(32n)), w, L.adc_zero(32n, w, False{}))

def one_copy(aligned: Bool, +d: U32, +dst: Tree.Tree<U32>, +v: U32,
    fit: {B.b8(v) == v : U32}) ->
    {Packed.copy.dst(aligned, 1, Tree.Leaf{v}, dst, 0, d) == Packed.poke(dst, d, v) : Tree.Tree<U32>}:
  match aligned:
    case False{}:
      %fit : {Packed.poke(dst, d, B.b8(v)) == Packed.poke(dst, d, _) : Tree.Tree<U32>}
      {==}
    case True{}:
      %Equal.sym(U32, U32.add(d, 0), d, add_zero(d)) :
        {Packed.poke(dst, _, B.b8(v)) == Packed.poke(dst, d, v) : Tree.Tree<U32>}
      %fit : {Packed.poke(dst, d, B.b8(v)) == Packed.poke(dst, d, _) : Tree.Tree<U32>}
      {==}

def one_append(+n: U32, +t: Tree.Tree<U32>, +v: U32, fit: {B.b8(v) == v : U32}) ->
    {Packed.append(n, t, 1, Tree.Leaf{v}) == V.next(n, t, v) : Tree.Tree<U32>}:
  one_copy(U32.is_eq(U32.and(n, 3), 0), n, Packed.grow(n, t, U32.add(n, 1)), v, fit)

def exact(ok: Bool, +n: U32, +t: Tree.Tree<U32>, +v: U32, fit: {B.b8(v) == v : U32}) ->
    {P.byte.limit(ok, n, Tree.reify(U32, t), v) == P.append.limit(ok, V.bytes(n, t), V.bytes(1, Tree.Leaf{v})) : Result<&2, &1, P.Error, B.Bytes>}:
  match ok:
    case False{}: {==}
    case True{}:
      %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.byte.limit(True{}, n, Tree.reify(U32, t), v), V.view(V.Wrote{U32.add(n, 1), V.next(n, t, v)}), V.byte_exact(True{}, n, t, v)) :
        {_ == P.append.limit(True{}, V.bytes(n, t), V.bytes(1, Tree.Leaf{v})) : Result<&2, &1, P.Error, B.Bytes>}
      %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.append.limit(True{}, V.bytes(n, t), V.bytes(1, Tree.Leaf{v})), V.view(Field.append(True{}, n, t, 1, Tree.Leaf{v})), Field.append_exact(True{}, n, t, 1, Tree.Leaf{v})) :
        {V.view(V.Wrote{U32.add(n, 1), V.next(n, t, v)}) == _ : Result<&2, &1, P.Error, B.Bytes>}
      %one_append(n, t, v, fit) : {V.view(V.Wrote{U32.add(n, 1), _}) == V.view(Field.append(True{}, n, t, 1, Tree.Leaf{v})) : Result<&2, &1, P.Error, B.Bytes>}
      {==}

def or_comm(a: U32, b: U32) -> {U32.or(a, b) == U32.or(b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, x, y), Word.or(32n, y, x), F.word_or_comm(32n, x, y))

def one_pack(+v: U32, +fit: {B.b8(v) == v : U32}) ->
    {Packed.from_string(SCon{Chr{v}, SNil{}}) == Tree.Leaf{v} : Tree.Tree<U32>}:
  %Equal.sym(U32, U32.or(0, U32.shln(B.b8(v), 24n)), U32.or(U32.shln(B.b8(v), 24n), 0), or_comm(0, U32.shln(B.b8(v), 24n))) :
    {Tree.Leaf{U32.shrn(_, 24n)} == Tree.Leaf{v} : Tree.Tree<U32>}
  %Equal.sym(U32, B.b8(v), v, fit) :
    {Tree.Leaf{U32.shrn(U32.or(U32.shln(_, 24n), 0), 24n)} == Tree.Leaf{v} : Tree.Tree<U32>}
  Equal.cong(U32, Tree.Tree<U32>, w => Tree.Leaf{w}, U32.shrn(U32.or(U32.shln(v, 24n), 0), 24n), v, Tag.high_part(v, 0, 24, 8, {==}, fit, {==}))

def one_canonical(+v: U32, fit: {B.b8(v) == v : U32}, +limit: Nat,
    room: N.lt(4n, limit), cap: N.le(limit, L.pow2(32n))) ->
    {Local.canonical(Local.Bytes{1, Tree.reify(U32, Tree.Leaf{v})}) == True{} : Bool}:
  %one_pack(v, fit) : {Local.canonical(Local.Bytes{1, Tree.reify(U32, _)}) == True{} : Bool}
  %Packed.from_bridge(SCon{Chr{v}, SNil{}}) : {Local.canonical(_) == True{} : Bool}
  Reverse.canonical_from_string(SCon{Chr{v}, SNil{}}, limit, room, cap)

def one_text(+v: U32, fit: {B.b8(v) == v : U32}) ->
    {Local.to_string(Local.Bytes{1, Tree.reify(U32, Tree.Leaf{v})}) == SCon{Chr{v}, SNil{}} : String}:
  %Equal.sym(String, Local.to_string(Local.Bytes{1, Tree.reify(U32, Tree.Leaf{v})}), Packed.to_string(1, Tree.Leaf{v}), Packed.to_bridge(1, Tree.Leaf{v})) :
    {_ == SCon{Chr{v}, SNil{}} : String}
  Equal.cong(U32, String, b => SCon{Chr{b}, SNil{}}, B.b8(v), v, fit)

def extend(+n: U32, +t: Tree.Tree<U32>, +v: U32, +fit: {B.b8(v) == v : U32}, +limit: Nat,
    +room: N.lt(Nat.add(Nat.add(U32.to_nat(n), 1n), 3n), limit), +cap: N.le(limit, L.pow2(32n)),
    old: {Local.canonical(Local.Bytes{n, Tree.reify(U32, t)}) == True{} : Bool}) ->
    {Local.to_string(Local.Bytes{U32.add(n, 1), Tree.reify(U32, V.next(n, t, v))}) == Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ++ SCon{Chr{v}, SNil{}} : String} &
    {Local.canonical(Local.Bytes{U32.add(n, 1), Tree.reify(U32, V.next(n, t, v))}) == True{} : Bool}:
  +en = U32.add(n, 1)
  %one_append(n, t, v, fit) :
    {Local.to_string(Local.Bytes{en, Tree.reify(U32, _)}) == Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ++ SCon{Chr{v}, SNil{}} : String} &
    {Local.canonical(Local.Bytes{en, Tree.reify(U32, _)}) == True{} : Bool}
  %one_text(v, fit) :
    {Local.to_string(Local.Bytes{en, Tree.reify(U32, Packed.append(n, t, 1, Tree.Leaf{v}))}) == Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}) ++ _ : String} &
    {Local.canonical(Local.Bytes{en, Tree.reify(U32, Packed.append(n, t, 1, Tree.Leaf{v}))}) == True{} : Bool}
  Buffer.append_tree(n, t, 1, Tree.Leaf{v}, old,
    one_canonical(v, fit, limit, N.lt_of_le_of_lt(4n, Nat.add(Nat.add(U32.to_nat(n), 1n), 3n), limit,
      N.add_le_add_right(1n, Nat.add(U32.to_nat(n), 1n), 3n, N.le_add_left(1n, U32.to_nat(n))), room), cap), limit, room, cap)
