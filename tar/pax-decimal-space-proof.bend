import Base
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ../bytes/append-proof.bend as Packed
import ../bytes/decimal-proof.bend as D
import ../lemmas/array.bend as Tree

def plus(a: List<&2, U32>, +b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}: b
    case x <> t: x <> plus(t, b)

def digits_tail(f: Nat, +v: U32, +pre: List<&2, U32>, +tail: List<&2, U32>) ->
    {Dec.digits(f, v, plus(pre, tail)) == plus(Dec.digits(f, v, pre), tail) : List<&2, U32>}:
  match f:
    case 0n: {==}
    case 1n+ +k: digits_tail(k, D.quotient(v), Dec.digit(v) <> pre, tail)

def join(a: List<&2, U32>, +b: List<&2, U32>, +t: Tree.Tree<U32>, +p: U32,
    head: H.ReadSpan(a, t, p), tail: H.ReadSpan(b, t, Packed.advance(H.span.len(a), p))) -> H.ReadSpan(plus(a, b), t, p):
  match a:
    case Nil{}: tail
    case +x <> +xs:
      (h, rest) = head
      (h, join(xs, b, t, U32.add(p, 1), rest, tail))

def spaced(+f: Nat, +v: U32, +t: Tree.Tree<U32>, +p: U32,
    digits: H.ReadSpan(Dec.digits(f, v, Nil{}), t, p),
    space: H.ReadSpan(32 <> Nil{}, t, Packed.advance(H.span.len(Dec.digits(f, v, Nil{})), p))) ->
    H.ReadSpan(Dec.digits(f, v, 32 <> Nil{}), t, p):
  %Equal.sym(List<&2, U32>, Dec.digits(f, v, 32 <> Nil{}), plus(Dec.digits(f, v, Nil{}), 32 <> Nil{}), digits_tail(f, v, Nil{}, 32 <> Nil{})) : H.ReadSpan(_, t, p)
  join(Dec.digits(f, v, Nil{}), 32 <> Nil{}, t, p, digits, space)
