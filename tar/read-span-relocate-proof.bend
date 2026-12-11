import Base
import ./header-proof.bend as H
import ./header-relocate-proof.bend as Rel
import ./name-accepted-proof.bend as N
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree

def relocate(xs: List<&2, U32>, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    before: H.ReadSpan(xs, a, p), same: Rel.BytesAt(H.span.len(xs), a, b, p, q)) -> H.ReadSpan(xs, b, q):
  match xs:
    case Nil{}: Unit{}
    case +x <> +tail:
      (ea, ta) = before
      (eb, tb) = same
      (Equal.trans(U32, Packed.peek(b, q), Packed.peek(a, p), x,
        Equal.sym(U32, Packed.peek(a, p), Packed.peek(b, q), eb), ea),
       relocate(tail, a, b, U32.add(p, 1), U32.add(q, 1), ta, tb))

def observed(f: Nat, +t: Tree.Tree<U32>, +p: U32) -> H.ReadSpan(N.observations(f, t, p), t, p):
  match f:
    case 0n: Unit{}
    case 1n+k: ({==}, observed(k, t, U32.add(p, 1)))

def agreement(xs: List<&2, U32>, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    old: H.ReadSpan(xs, a, p), new: H.ReadSpan(xs, b, q)) -> Rel.BytesAt(H.span.len(xs), a, b, p, q):
  match xs:
    case Nil{}: Unit{}
    case +x <> +tail:
      (ea, ta) = old
      (eb, tb) = new
      (Equal.trans(U32, Packed.peek(a, p), x, Packed.peek(b, q), ea, Equal.sym(U32, Packed.peek(b, q), x, eb)),
       agreement(tail, a, b, U32.add(p, 1), U32.add(q, 1), ta, tb))
