# slice at offset 9 reads the same string the byte model drops and takes.
import Base
import ../bytes/bytes.bend as Bytes
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def read_slice(+m: U32, +len: U32, +t: Tree.Tree<U32>, +limit: Nat,
    +c: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
    +b: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Bytes.Bytes{Slice.slice_count(9, m, len), Tree.reify(U32, Slice.slice_tree(9, m, len, t))}) ==
      String.take(String.drop(Bytes.to_string(Bytes.Bytes{len, Tree.reify(U32, t)}), U32.to_nat(9)), U32.to_nat(m)) : String}:
  Slice.slice_str.tree(len, t, 9, m, c, limit, b, fits)
