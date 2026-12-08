import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import ./utf8-spec.bend as Spec

def read(+s: String, +t: Tree.Tree<U32>, +i: U32, reads: Packed.Reads(s, t, i)) ->
    {Spec.read(String.length(s), Bytes.peek(Tree.reify(U32, t), i), i) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      (head, rest) = reads
      +p = Packed.peek(t, i)
      +next = (i + 1 : U32)
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), p), Hub.peek(t, i)) :
        {Spec.read(1n+String.length(tail), _, i) == s : String}
      %Equal.sym(U32, p, c, head) : {Spec.emit(_, Spec.read(String.length(tail), Bytes.peek(Tree.reify(U32, t), next), next)) == s : String}
      Equal.cong(String, String, r => Spec.emit(c, r), Spec.read(String.length(tail), Bytes.peek(Tree.reify(U32, t), next), next), tail, read(tail, t, next, rest))

def from_string(+s: String, +limit: Nat, +fit: N.le(limit, Lemmas.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(s), 3n), limit)) -> {Spec.octets(Bytes.from_string(s)) == Packed.mask(s) : String}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  +small = N.lt_of_le_of_lt(String.length(s), Nat.add(String.length(s), 3n), limit, N.le_add_right(String.length(s), 3n), bound)
  +h : N.lt(Nat.add(String.length(s), 0n), limit) = (
    %Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), N.add_zero(String.length(s))) : N.lt(_, limit)
    small)
  +len = Equal.trans(Nat, U32.to_nat(n), Nat.add(String.length(s), 0n), String.length(s), Packed.count_nat(s, 0, limit, fit, h), N.add_zero(String.length(s)))
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), Bytes.Bytes{n, Tree.reify(U32, t)}, Hub.from_string.tree(s)) :
    {Spec.octets(_) == Packed.mask(s) : String}
  %Equal.sym(Nat, U32.to_nat(n), String.length(s), len) :
    {Spec.read(_, Bytes.peek(Tree.reify(U32, t), 0), 0) == Packed.mask(s) : String}
  %Packed.mask_length(s) : {Spec.read(_, Bytes.peek(Tree.reify(U32, t), 0), 0) == Packed.mask(s) : String}
  read(Packed.mask(s), t, 0, Packed.canonical_reads(s, SNil{}, limit, bound, fit))
