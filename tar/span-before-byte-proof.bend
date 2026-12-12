import Base
import ./header-frame-proof.bend as F
import ./header-proof.bend as H
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def span(+xs: List<&2, U32>, +t: Tree.Tree<U32>, +d: Nat, +limit: Nat, +i: U32, +j: U32, +v: U32,
    shape: Shape.shape(d, Packed.as_bits(t)) & Shape.shape(d, Packed.as_bits(t)),
    +hd: N.lt(d, 32n), +hl: N.le(limit, Nat.mul(L.pow2(d), 4n)), +hu: N.le(limit, L.pow2(32n)),
    +before: N.le(Nat.add(H.span.len(xs), U32.to_nat(i)), U32.to_nat(j)), +at: N.lt(U32.to_nat(j), limit),
    old: H.ReadSpan(xs, t, i)) -> H.ReadSpan(xs, Packed.poke(t, j, v), i):
  match xs shape old:
    case Nil{} _ _: Unit{}
    case +x <> +tail Tuple{a, b} Tuple{head, rest}:
      +n = H.span.len(tail)
      +e = F.span.increment(i, j, n, limit, before, at, hu)
      (Equal.trans(U32, Packed.peek(Packed.poke(t, j, v), i), Packed.peek(t, i), x,
        F.text.frame.head(t, d, limit, i, j, v, a, hd, hl, F.span.order(i, j, n, before), at), head),
       span(tail, t, d, limit, U32.add(i, 1), j, v, Shape.shape_copy(d, Packed.as_bits(t), b), hd, hl, hu,
         F.span.advance.le(i, n, U32.to_nat(j), e, before), at, rest))
