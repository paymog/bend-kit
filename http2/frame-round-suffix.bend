import Base
import ./http2.bend as H
import ./frame-append-empty.bend as Empty
import ./frame-bytes-proof.bend as Wire
import ./frame-consume-proof.bend as Consume
import ./frame-header-proof.bend as Head
import ../lemmas/array.bend as Tree
import ./frame-split-proof.bend as Split
import ./frame-window-proof.bend as Window
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def extend_tree(+max: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, f: H.Frame, +lim: Nat,
    cp: Wire.Canon(a, t), +cr: Wire.Canon(b, u),
    +bound: Window.SumBound(a, b, lim), +fits: MNat.le(lim, Lemmas.pow2(32n)),
    exact: {H.parse(max, Head.buf(a, t)) == H.Got{f, Bytes.new(0)} : H.Decode}) ->
    {H.parse(max, Bytes.append(Head.buf(a, t), Head.buf(b, u))) == H.Got{f, Head.buf(b, u)} : H.Decode}:
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  +n = Nat.add(an, bn)
  br : Wire.Bounded(b, lim) = MNat.lt_of_le_of_lt(Nat.add(bn, 3n), Nat.add(n, 3n), lim,
    MNat.add_le_add_right(bn, n, 3n, MNat.le_add_left(bn, an)), bound)
  -prefix = Head.buf(a, t)
  -rest = Head.buf(b, u)
  %Equal.sym(H.Decode, H.parse(max, Bytes.append(prefix, rest)),
      Consume.advance(H.parse(max, prefix), rest, H.parse(max, Bytes.append(prefix, rest))),
      Split.split(max, Head.buf(a, t), Head.buf(b, u), lim, cp, cr, bound, fits)) : {_ == H.Got{f, rest} : H.Decode}
  %Equal.sym(H.Decode, H.parse(max, prefix), H.Got{f, Bytes.new(0)}, exact) :
    {Consume.advance(_, rest, H.parse(max, Bytes.append(prefix, rest))) == H.Got{f, rest} : H.Decode}
  %Equal.sym(Bytes.Bytes, Bytes.append(Bytes.new(0), rest), rest, Empty.left(b, u, lim, cr, br, fits)) :
    {H.Got{f, _} == H.Got{f, rest} : H.Decode}
  {==}

def snapshot(+max: U32, +a: U32, +t: Tree.Tree<U32>, +b: U32, -src: Array<U32>, f: H.Frame, +lim: Nat,
    cp: Wire.Canon(a, t), cr: {Wire.canonical(Bytes.Bytes{b, src}) == True{} : Bool},
    bound: Window.SumBound(a, b, lim), fits: MNat.le(lim, Lemmas.pow2(32n)),
    exact: {H.parse(max, Head.buf(a, t)) == H.Got{f, Bytes.new(0)} : H.Decode}, snap: Tree.Snapshot(U32, src)) ->
    {H.parse(max, Bytes.append(Head.buf(a, t), Bytes.Bytes{b, src})) == H.Got{f, Bytes.Bytes{b, src}} : H.Decode}:
  match snap:
    case Tuple{+u, Tuple{+e, _}}:
      canon : Wire.Canon(b, u) = (%Equal.sym(Array<U32>, Tree.reify(U32, u), src, e) : {Wire.canonical(Bytes.Bytes{b, _}) == True{} : Bool}; cr)
      %e : {H.parse(max, Bytes.append(Head.buf(a, t), Bytes.Bytes{b, _})) == H.Got{f, Bytes.Bytes{b, _}} : H.Decode}
      extend_tree(max, a, t, b, u, f, lim, cp, canon, bound, fits, exact)

def extend(+max: U32, +a: U32, +t: Tree.Tree<U32>, rest: Bytes.Bytes, f: H.Frame, +lim: Nat,
    cp: Wire.Canon(a, t), cr: {Wire.canonical(rest) == True{} : Bool},
    bound: Window.SumBound(a, Wire.size(rest), lim), fits: MNat.le(lim, Lemmas.pow2(32n)),
    exact: {H.parse(max, Head.buf(a, t)) == H.Got{f, Bytes.new(0)} : H.Decode}) ->
    {H.parse(max, Bytes.append(Head.buf(a, t), rest)) == H.Got{f, rest} : H.Decode}:
  match rest:
    case Bytes.Bytes{+b, src}:
      snapshot(max, a, t, b, src, f, lim, cp, cr, bound, fits, exact, Tree.snapshot(U32, src))
