import Base
import ./head-resume-proof.bend as Head
import ./head-append-proof.bend as Append
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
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

def pack(+s: String) -> Bytes.Bytes:
  Head.Buf(Local.count(s, 0), Packed.from_string(s))

def from_pack(+s: String) -> {Bytes.from_string(s) == pack(s) : Bytes.Bytes}:
  %Packed.from_bridge(s) : {Bytes.from_string(s) == relink(_) : Bytes.Bytes}
  from_local(s)

def split_bound(+a: String, +b: String, +limit: Nat, size: TextBound(a ++ b, limit)) ->
    MNat.lt(Nat.add(Nat.add(String.length(a), String.length(b)), 3n), limit):
  %Packed.length_append(a, b) :
    MNat.lt(Nat.add(_, 3n), limit)
  size

def right_bound(+a: U32, +b: U32, +limit: Nat, size: Append.SumBound(a, b, limit)) -> Head.Bounded(b, limit):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  MNat.lt_of_le_of_lt(Nat.add(y, 3n), Nat.add(Nat.add(x, y), 3n), limit,
    MNat.add_le_add_right(y, Nat.add(x, y), 3n, MNat.le_add_left(y, x)), size)

def append_text(+a: String, +b: String, +limit: Nat, +sa: TextBound(a, limit), +sb: TextBound(b, limit),
    +total: TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)), -out: String,
    text: {out == Bytes.to_string(pack(a)) ++ Bytes.to_string(pack(b)) : String}) ->
    {out == Bytes.to_string(pack(a ++ b)) : String}:
  %Equal.sym(String, Bytes.to_string(pack(a ++ b)), Packed.mask(a ++ b), from_octets(a ++ b, limit, total, fits)) :
    {out == _ : String}
  %Equal.sym(String, Packed.mask(a ++ b), Packed.mask(a) ++ Packed.mask(b), Model.mask_append(a, b)) : {out == _ : String}
  %from_octets(a, limit, sa, fits) : {out == _ ++ Packed.mask(b) : String}
  %from_octets(b, limit, sb, fits) : {out == Bytes.to_string(pack(a)) ++ _ : String}
  text

def append_of(+a: String, +b: String, +limit: Nat, +sa: TextBound(a, limit), +sb: TextBound(b, limit),
    +total: TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    +size: Append.SumBound(Local.count(a, 0), Local.count(b, 0), limit),
    facts: Append.ResumeFacts(Local.count(a, 0), Packed.from_string(a), Local.count(b, 0), Packed.from_string(b))) ->
    {Bytes.append(pack(a), pack(b)) == pack(a ++ b) : Bytes.Bytes}:
  (canon, text) = facts
  +x = Local.count(a, 0)
  +y = Local.count(b, 0)
  +z = Local.count(a ++ b, 0)
  +r = Packed.append(x, Packed.from_string(a), y, Packed.from_string(b))
  +bridge = Hub.append_bridge(x, Packed.from_string(a), y, Packed.from_string(b))
  %Equal.sym(Bytes.Bytes, Bytes.append(pack(a), pack(b)), Head.Buf(U32.add(x, y), r), bridge) :
    {_ == pack(a ++ b) : Bytes.Bytes}
  canonical_equal(U32.add(x, y), r, z, Packed.from_string(a ++ b), limit,
    canon, from_canonical(a ++ b, limit, total, fits), Append.sum_bound(x, y, limit, size, fits), from_bounded(a ++ b, limit, total, fits), fits,
    append_text(a, b, limit, sa, sb, total, fits, Bytes.to_string(Head.Buf(U32.add(x, y), r)), text))

def prefix_bound(+a: String, +b: String, +limit: Nat, total: TextBound(a ++ b, limit)) -> TextBound(a, limit):
  +na = String.length(a)
  +nb = String.length(b)
  +sum = Nat.add(na, nb)
  MNat.lt_of_le_of_lt(Nat.add(na, 3n), Nat.add(sum, 3n), limit,
    MNat.add_le_add_right(na, sum, 3n, MNat.le_add_right(na, nb)), split_bound(a, b, limit, total))

def suffix_bound(+a: String, +b: String, +limit: Nat, total: TextBound(a ++ b, limit)) -> TextBound(b, limit):
  +na = String.length(a)
  +nb = String.length(b)
  +sum = Nat.add(na, nb)
  MNat.lt_of_le_of_lt(Nat.add(nb, 3n), Nat.add(sum, 3n), limit,
    MNat.add_le_add_right(nb, sum, 3n, MNat.le_add_left(nb, na)), split_bound(a, b, limit, total))

def sum_words(+a: String, +b: String, +limit: Nat, +total: TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    Append.SumBound(Local.count(a, 0), Local.count(b, 0), limit):
  +na = String.length(a)
  +nb = String.length(b)
  +x = Local.count(a, 0)
  +y = Local.count(b, 0)
  %Equal.sym(Nat, U32.to_nat(x), na, length_word(a, limit, prefix_bound(a, b, limit, total), fits)) : MNat.lt(Nat.add(Nat.add(_, U32.to_nat(y)), 3n), limit)
  %Equal.sym(Nat, U32.to_nat(y), nb, length_word(b, limit, suffix_bound(a, b, limit, total), fits)) : MNat.lt(Nat.add(Nat.add(na, _), 3n), limit)
  split_bound(a, b, limit, total)

def append(+a: String, +b: String, +limit: Nat, +total: TextBound(a ++ b, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.append(Bytes.from_string(a), Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes}:
  +sa = prefix_bound(a, b, limit, total)
  +sb = suffix_bound(a, b, limit, total)
  +x = Local.count(a, 0)
  +y = Local.count(b, 0)
  +size = sum_words(a, b, limit, total, fits)
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a), pack(a), from_pack(a)) : {Bytes.append(_, Bytes.from_string(b)) == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(b), pack(b), from_pack(b)) : {Bytes.append(pack(a), _) == Bytes.from_string(a ++ b) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(a ++ b), pack(a ++ b), from_pack(a ++ b)) : {Bytes.append(pack(a), pack(b)) == _ : Bytes.Bytes}
  append_of(a, b, limit, sa, sb, total, fits, size,
    Append.facts(x, Packed.from_string(a), y, Packed.from_string(b), limit,
      from_canonical(a, limit, sa, fits), from_canonical(b, limit, sb, fits), size, fits))

def mask_pack(+s: String, +limit: Nat, +size: TextBound(s, limit), +fits: MNat.le(limit, Lemmas.pow2(32n))) ->
    {Bytes.from_string(Packed.mask(s)) == Bytes.from_string(s) : Bytes.Bytes}:
  +n = Local.count(s, 0)
  +t = Packed.from_string(s)
  %from_octets(s, limit, size, fits) : {Bytes.from_string(_) == Bytes.from_string(s) : Bytes.Bytes}
  %Equal.sym(Bytes.Bytes, Bytes.from_string(s), pack(s), from_pack(s)) : {Bytes.from_string(Bytes.to_string(pack(s))) == _ : Bytes.Bytes}
  canonical_repack(n, t, limit, from_canonical(s, limit, size, fits), from_bounded(s, limit, size, fits), fits)
