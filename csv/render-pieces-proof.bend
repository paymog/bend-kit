import Base
import ./concat-strings-proof.bend as Count
import ./quote-pieces-proof.bend as Q
import ./roundtrip-model.bend as M
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+xs: List<&2, String>) -> {String.length(Q.forward(xs, SNil{})) == Count.width(xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +rest}:
      +r = Q.forward(rest, SNil{})
      +n = String.length(x)
      Equal.trans(Nat, String.length(x ++ r), Nat.add(n, String.length(r)), Nat.add(n, Count.width(rest)), Packed.length_append(x, r),
        Equal.cong(Nat, Nat, k => Nat.add(n, k), String.length(r), Count.width(rest), width(rest)))

def reverse.octets(+xs: List<&2, String>, +acc: List<&2, String>, hs: Count.OctetPieces(xs), past: Count.OctetPieces(acc)) ->
    Count.OctetPieces(List.reverse.go(&2, String, xs, acc)):
  match xs:
    case Nil{}: past
    case Con{+x, +rest}:
      (h, t) = hs
      reverse.octets(rest, x <> acc, t, (h, past))

def render(+xs: List<&2, String>, +lim: Nat, +fit: N.le(lim, L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(Q.render(xs, SNil{})), 3n), lim), octets: Count.OctetPieces(xs)) ->
    {Bytes.concat(List.reverse(&1, Bytes.Bytes, M.bytes.row(xs))) == Bytes.from_string(Q.render(xs, SNil{})) : Bytes.Bytes}:
  +rev = List.reverse(&2, String, xs)
  +front = Q.forward(rev, SNil{})
  +out = Q.render(xs, SNil{})
  +text = Q.rendering(xs, Nil{}, SNil{})
  +total : N.lt(Nat.add(Count.width(rev), 3n), lim) =
    (%width(rev) : N.lt(Nat.add(_, 3n), lim); %Equal.sym(String, front, out, text) : N.lt(Nat.add(String.length(_), 3n), lim); bound)
  %Equal.sym(List<&1, Bytes.Bytes>, List.reverse(&1, Bytes.Bytes, M.bytes.row(xs)), M.bytes.row(rev), Q.mapping(xs, Nil{})) :
    {Bytes.concat(_) == Bytes.from_string(out) : Bytes.Bytes}
  %text : {Bytes.concat(M.bytes.row(rev)) == Bytes.from_string(_) : Bytes.Bytes}
  Count.exact(rev, lim, fit, total, reverse.octets(xs, Nil{}, octets, Unit{}))
