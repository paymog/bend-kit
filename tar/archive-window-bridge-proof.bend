import Base
import ./archive-copy-proof.bend as A
import ./window-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/canonical-model.bend as M
import ../bytes/ops-proof.bend as Ops
import ../bytes/slice-proof.bend as Slice
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def from_content(+t: Tree.Tree<U32>, +n: U32, +p: Nat, +m: Nat, +lim: Nat,
    sh: Shape.shape(Local.depth(Local.words(n)), Packed.as_bits(t)), need: N.lt(Nat.add(U32.to_nat(n), 3n), lim), hu: N.le(lim, L.pow2(32n)),
    inside: N.le(Nat.add(p, m), U32.to_nat(n))) ->
    {W.window(p, m, A.content(n, t)) == W.window(p, m, M.bytes_of(t)) : String}:
  %Equal.sym(String, A.content(n, t), M.take_s(U32.to_nat(n), M.bytes_of(t)), Ops.str_tree(n, t, sh, lim, need, hu)) :
    {W.window(p, m, _) == W.window(p, m, M.bytes_of(t)) : String}
  Slice.window_prefix(p, m, U32.to_nat(n), M.bytes_of(t), inside)

def bridge(+a: Tree.Tree<U32>, +n: U32, +b: Tree.Tree<U32>, +r: U32, +p: Nat, +q: Nat, +m: Nat,
    e: {W.window(p, m, A.content(n, a)) == W.window(q, m, A.content(r, b)) : String},
    ea: {W.window(p, m, A.content(n, a)) == W.window(p, m, M.bytes_of(a)) : String},
    eb: {W.window(q, m, A.content(r, b)) == W.window(q, m, M.bytes_of(b)) : String}) ->
    {W.window(p, m, M.bytes_of(a)) == W.window(q, m, M.bytes_of(b)) : String}:
  %ea : {_ == W.window(q, m, M.bytes_of(b)) : String}
  %eb : {W.window(p, m, A.content(n, a)) == _ : String}
  e
