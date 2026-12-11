import Base
import ./tar.bend as Tar
import ./header-proof.bend as H
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def Words(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32) -> Type:
  match f:
    case 0n: Unit
    case 1n+p: {Tree.read(U32, block, k) == Tree.read(U32, archive, j) : U32} & Words(p, block, archive, U32.add(k, 1), U32.add(j, 1))

def sum(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32, +acc: U32, words: Words(f, block, archive, k, j)) ->
    {H.sum(f, block, k, acc) == H.sum(f, archive, j, acc) : U32}:
  match f:
    case 0n: {==}
    case 1n+p:
      (head, tail) = words
      +before = Tree.read(U32, block, k)
      +next = U32.add(acc, Tar.wsum(before))
      %head :
        {H.sum(p, block, U32.add(k, 1), next) == H.sum(p, archive, U32.add(j, 1), U32.add(acc, Tar.wsum(_))) : U32}
      sum(p, block, archive, U32.add(k, 1), U32.add(j, 1), next, tail)

def at(f: Nat, +block: Tree.Tree<U32>, +archive: Tree.Tree<U32>, +k: U32, +j: U32, index: Nat, within: N.lt(index, f), over: Words(f, block, archive, k, j)) ->
    {Tree.read(U32, block, Packed.advance(index, k)) == Tree.read(U32, archive, Packed.advance(index, j)) : U32}:
  match f index:
    case 0n _:
      Empty.absurd({Tree.read(U32, block, Packed.advance(index, k)) == Tree.read(U32, archive, Packed.advance(index, j)) : U32}, N.lt_zero(index)(within))
    case 1n+p 0n:
      (head, rest) = over
      head
    case 1n+p 1n+i:
      (head, rest) = over
      at(p, block, archive, U32.add(k, 1), U32.add(j, 1), i, within, rest)
