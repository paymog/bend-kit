import Base
import ./archive-bounds-proof.bend as B
import ./tar.bend as Tar
import ./terminator-proof.bend as End
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def bsum(+f: Nat, +t: Tree.Tree<U32>, +p: U32, e: {f == 128n : Nat}, z: End.ZeroWords(f, t, p)) ->
    {Tar.bsum(Tree.reify(U32, t), p) == (Tree.reify(U32, t), 0) : Array<U32> & U32}:
  %e : {Tar.bsum.go(_, Array.get(U32, Tree.reify(U32, t), p), p, 0) == (Tree.reify(U32, t), 0) : Array<U32> & U32}
  End.zero.bridge(f, t, p, End.zero.sum(f, t, p, z))

def step(+f: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, -acc: List<&1, Tar.Entry>, +fuel: {f == 128n : Nat},
    head_fit: N.le(Nat.add(U32.to_nat(p), 512n), U32.to_nat(n)),
    next_fit: N.le(Nat.add(U32.to_nat(U32.add(p, 512)), 512n), U32.to_nat(n)),
    head: End.ZeroWords(f, t, U32.shrn(p, 2n)), next: End.ZeroWords(f, t, U32.shrn(U32.add(p, 512), 2n))) ->
    {Tar.step(End.cursor(n, t, p, 0), Tar.Pax{None{}, None{}}, acc) ==
      (End.cursor(n, t, U32.add(U32.add(p, 512), 512), 0), Tar.SOk{List.reverse(&1, Tar.Entry, acc)}) : Bytes.Cursor & Tar.St}:
  +q = U32.add(p, 512)
  +hi = N.le_refl(U32.to_nat(n))
  End.header.step(n, t, p, 0, acc,
    B.cursor(n, p, 0, n, 512, N.zero_le(U32.to_nat(p)), hi, head_fit), End.zero.header(n, t, p, bsum(f, t, U32.shrn(p, 2n), fuel, head)),
    End.end.read(n, t, q, 0, acc,
      B.cursor(n, q, 0, n, 512, N.zero_le(U32.to_nat(q)), hi, next_fit), End.zero.next(n, t, q, bsum(f, t, U32.shrn(q, 2n), fuel, next))))
