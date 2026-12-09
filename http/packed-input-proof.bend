import Base
import ./head-resume-proof.bend as Head
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def relink(b: Local.Bytes) -> Bytes.Bytes:
  Local.Bytes{n, a} = b
  Bytes.Bytes{n, a}

def from_local(+s: String) -> {Bytes.from_string(s) == relink(Local.from_string(s)) : Bytes.Bytes}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  %Equal.sym(Local.Bytes, Local.from_string(s), Local.Bytes{n, Tree.reify(U32, t)}, Packed.from_bridge(s)) :
    {Bytes.from_string(s) == relink(_) : Bytes.Bytes}
  Hub.from_string.tree(s)

def repack_from(+n: U32, +t: Tree.Tree<U32>, +s: String, +local: String, text: {s == local : String},
    round: {Local.from_string(local) == Local.Bytes{n, Tree.reify(U32, t)} : Local.Bytes}) ->
    {Bytes.from_string(s) == Head.Buf(n, t) : Bytes.Bytes}:
  Equal.trans(Bytes.Bytes, Bytes.from_string(s), Bytes.from_string(local), Head.Buf(n, t),
    Equal.cong(String, Bytes.Bytes, x => Bytes.from_string(x), s, local, text),
    Equal.trans(Bytes.Bytes, Bytes.from_string(local), relink(Local.from_string(local)), Head.Buf(n, t), from_local(local),
      Equal.cong(Local.Bytes, Bytes.Bytes, relink, Local.from_string(local), Local.Bytes{n, Tree.reify(U32, t)}, round)))

def canonical_repack(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, canon: Head.Canon(n, t),
    size: Head.Bounded(n, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_string(Bytes.to_string(Head.Buf(n, t))) == Head.Buf(n, t) : Bytes.Bytes}:
  repack_from(n, t, Bytes.to_string(Head.Buf(n, t)), Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}),
    Hub.to_string.same(n, t), Reverse.reverse.tree(n, t, canon, limit, size, fits))

def canonical_equal(+n: U32, +t: Tree.Tree<U32>, +m: U32, +u: Tree.Tree<U32>, +limit: Nat,
    ca: Head.Canon(n, t), cb: Head.Canon(m, u), sa: Head.Bounded(n, limit), sb: Head.Bounded(m, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    text: {Bytes.to_string(Head.Buf(n, t)) == Bytes.to_string(Head.Buf(m, u)) : String}) ->
    {Head.Buf(n, t) == Head.Buf(m, u) : Bytes.Bytes}:
  +a = Bytes.to_string(Head.Buf(n, t))
  +b = Bytes.to_string(Head.Buf(m, u))
  %canonical_repack(n, t, limit, ca, sa, fits) : {_ == Head.Buf(m, u) : Bytes.Bytes}
  %canonical_repack(m, u, limit, cb, sb, fits) : {Bytes.from_string(a) == _ : Bytes.Bytes}
  Equal.cong(String, Bytes.Bytes, x => Bytes.from_string(x), a, b, text)

def TextBound(+s: String, +limit: Nat) -> Data:
  MNat.lt(Nat.add(String.length(s), 3n), limit)

def length_word(+s: String, +limit: Nat, size: TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {U32.to_nat(Local.count(s, 0)) == String.length(s) : Nat}:
  +n = String.length(s)
  +small : MNat.lt(n, limit) = MNat.lt_of_le_of_lt(n, Nat.add(n, 3n), limit, MNat.le_add_right(n, 3n), size)
  %MNat.add_zero(n) : {U32.to_nat(Local.count(s, 0)) == _ : Nat}
  Packed.count_nat(s, 0, limit, fits, (%MNat.add_zero_sym(n) : MNat.lt(_, limit); small))

def from_bounded(+s: String, +limit: Nat, +size: TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    Head.Bounded(Local.count(s, 0), limit):
  %Equal.sym(Nat, U32.to_nat(Local.count(s, 0)), String.length(s), length_word(s, limit, size, fits)) : MNat.lt(Nat.add(_, 3n), limit)
  size

def from_canonical(+s: String, +limit: Nat, size: TextBound(s, limit), fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    Head.Canon(Local.count(s, 0), Packed.from_string(s)):
  %Packed.from_bridge(s) : {Local.canonical(_) == True{} : Bool}
  Reverse.canonical_from_string(s, limit, size, fits)

def from_octets(+s: String, +limit: Nat, +size: TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.to_string(Head.Buf(Local.count(s, 0), Packed.from_string(s))) == Packed.mask(s) : String}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  %Equal.sym(String, Bytes.to_string(Head.Buf(n, t)), Local.to_string(Local.Bytes{n, Tree.reify(U32, t)}), Hub.to_string.same(n, t)) :
    {_ == Packed.mask(s) : String}
  %Packed.from_bridge(s) : {Local.to_string(_) == Packed.mask(s) : String}
  Packed.canonical_roundtrip(s, limit, size, fits)
