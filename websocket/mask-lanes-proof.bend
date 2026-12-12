import Base
import ./mask-word-proof.bend as Mask
import ../bytes/append-proof.bend as Packed
import ../bits/bits.bend as Bits
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as MNat

def slot(+i: U32) -> U32:
  U32.shrn(i, 2n)

def offset(+i: U32) -> Nat:
  U32.to_nat(U32.mul(U32.and(i, 3), 8))

def trim.other(whole: Bool, +t: Tree.Tree<U32>, +at: U32, +bits: U32, +i: U32, apart: {Packed.apart(t, at, slot(i)) == True{} : Bool}) ->
    {Packed.peek(Mask.trim_tree.if(whole, t, at, bits), i) == Packed.peek(t, i) : U32}:
  match whole:
    case True{}:
      {==}
    case False{}:
      +v = U32.and(Tree.read(U32, t, at), Bits.mask(bits))
      %Packed.read_set_other(t, at, slot(i), v, apart) :
        {Mask.lane(offset(i), Tree.read(U32, Packed.set(t, at, v), slot(i))) == Mask.lane(offset(i), _) : U32}
      {==}

def trim.same(whole: Bool, +t: Tree.Tree<U32>, +bits: U32, +i: U32, h: MNat.le(Nat.add(offset(i), 8n), U32.to_nat(bits))) ->
    {Packed.peek(Mask.trim_tree.if(whole, t, slot(i), bits), i) == Packed.peek(t, i) : U32}:
  match whole:
    case True{}:
      {==}
    case False{}:
      +at = slot(i)
      +w = Tree.read(U32, t, at)
      +v = U32.and(w, Bits.mask(bits))
      %Equal.sym(U32, Tree.read(U32, Packed.set(t, at, v), at), v, Packed.read_set(t, at, v)) :
        {Mask.lane(offset(i), _) == Mask.lane(offset(i), w) : U32}
      Mask.lane_trim(w, offset(i), bits, h)
