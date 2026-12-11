import Base
import ./frame-header-proof.bend as Head
import ./frame-bytes-proof.bend as Wire
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/PROOF.bend as BytesProof
import ../bytes/hub-proof.bend as Hub
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def SumBound(+a: U32, +b: U32, +lim: Nat) -> Data:
  MNat.lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), 3n), lim)

def sum(+a: U32, +b: U32, +lim: Nat, h: SumBound(a, b, lim), u: MNat.le(lim, Lemmas.pow2(32n))) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +n = Nat.add(U32.to_nat(a), U32.to_nat(b))
  Lemmas.u32_add_nat(a, b, MNat.lt_of_lt_of_le(n, lim, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(n, Nat.add(n, 3n), lim, MNat.le_add_right(n, 3n), h), u))

def shrink(+a: U32, +b: U32, +lim: Nat, h: MNat.le(U32.to_nat(a), U32.to_nat(b)), bound: Wire.Bounded(b, lim)) -> Wire.Bounded(a, lim):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  MNat.lt_of_le_of_lt(Nat.add(x, 3n), Nat.add(y, 3n), lim, MNat.add_le_add_right(x, y, 3n, h), bound)

def append_bound(+a: U32, +b: U32, +lim: Nat, +h: SumBound(a, b, lim), u: MNat.le(lim, Lemmas.pow2(32n))) -> Wire.Bounded(U32.add(a, b), lim):
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), sum(a, b, lim, h, u)) : MNat.lt(Nat.add(_, 3n), lim)
  h

def left_le(+a: U32, +b: U32, +lim: Nat, h: SumBound(a, b, lim), u: MNat.le(lim, Lemmas.pow2(32n))) -> MNat.le(U32.to_nat(a), U32.to_nat(U32.add(a, b))):
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), sum(a, b, lim, h, u)) : MNat.le(U32.to_nat(a), _)
  MNat.le_add_right(U32.to_nat(a), U32.to_nat(b))

def append_text(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, e:
    {Local.to_string(Local.Bytes{U32.add(a, b), Tree.reify(U32, Packed.append(a, t, b, u))}) ==
      Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String}) ->
    {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String}:
  +n = U32.add(a, b)
  +out = Packed.append(a, t, b, u)
  %Equal.sym(String, Wire.text(n, out), Local.to_string(Local.Bytes{n, Tree.reify(U32, out)}), Hub.to_string.same(n, out)) :
    {_ == Wire.text(a, t) ++ Wire.text(b, u) : String}
  %Equal.sym(String, Wire.text(a, t), Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}), Hub.to_string.same(a, t)) :
    {Local.to_string(Local.Bytes{n, Tree.reify(U32, out)}) == _ ++ Wire.text(b, u) : String}
  %Equal.sym(String, Wire.text(b, u), Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}), Hub.to_string.same(b, u)) :
    {Local.to_string(Local.Bytes{n, Tree.reify(U32, out)}) == Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ _ : String}
  e

def AppendFacts(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>) -> Type:
  {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String} &
    Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u))

def append_facts_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, r:
    {Local.to_string(Local.Bytes{U32.add(a, b), Tree.reify(U32, Packed.append(a, t, b, u))}) ==
      Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) ++ Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String} &
      Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u))) -> AppendFacts(a, t, b, u):
  (txt, canon) = r
  (append_text(a, t, b, u, txt), canon)

def append_facts(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat, ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), h: SumBound(a, b, lim), hu: MNat.le(lim, Lemmas.pow2(32n))) -> AppendFacts(a, t, b, u):
  append_facts_of(a, t, b, u, Buffer.append_tree(a, t, b, u, ca, cb, lim, h, hu))

def part(+n: U32, +t: Tree.Tree<U32>, +at: U32, +m: U32) -> Bytes.Bytes:
  Head.buf(Slice.slice_count(at, m, n), Slice.slice_tree(at, m, n, t))

def window(+n: U32, +t: Tree.Tree<U32>, +at: U32, +m: U32, +lim: Nat, c: Wire.Canon(n, t), h: Wire.Bounded(n, lim), u: MNat.le(lim, Lemmas.pow2(32n))) ->
    {Bytes.to_string(part(n, t, at, m)) == Model.take_s(U32.to_nat(m), Lane.drop_s(U32.to_nat(at), Wire.text(n, t))) : String}:
  +s = Wire.text(n, t)
  +j = U32.to_nat(at)
  +k = U32.to_nat(m)
  Equal.trans(String, Bytes.to_string(part(n, t, at, m)), String.take(String.drop(s, j), k), Model.take_s(k, Lane.drop_s(j, s)),
    Hub.slice.string(n, t, at, m, c, lim, h, u), Slice.window_bridge(s, j, k))

def slice_le(+n: U32, +at: U32, +m: U32) -> MNat.le(U32.to_nat(Slice.slice_count(at, m, n)), U32.to_nat(n)):
  +s = Slice.slice_start(at, n)
  +p = U32.sub(n, s)
  +ns = U32.to_nat(s)
  +nn = U32.to_nat(n)
  +np = U32.to_nat(p)
  +e = Lemmas.u32_sub_nat(n, s, Slice.min_le(at, n))
  +le : MNat.le(np, nn) = (%Equal.sym(Nat, np, Nat.sub(nn, ns), e) : MNat.le(_, nn); MNat.sub_le(nn, ns))
  MNat.le_trans(U32.to_nat(U32.min(m, p)), np, nn, Slice.min_le(m, p), le)

def same_bytes(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +lim: Nat,
    ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), ha: Wire.Bounded(a, lim), hb: Wire.Bounded(b, lim), hu: MNat.le(lim, Lemmas.pow2(32n)),
    txt: {Wire.text(a, t) == Wire.text(b, u) : String}) -> {Head.buf(a, t) == Head.buf(b, u) : Bytes.Bytes}:
  +e : {Local.to_string(Local.Bytes{a, Tree.reify(U32, t)}) == Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String} = (
    %Hub.to_string.same(a, t) : {_ == Local.to_string(Local.Bytes{b, Tree.reify(U32, u)}) : String}
    %Hub.to_string.same(b, u) : {Wire.text(a, t) == _ : String}
    txt)
  Equal.cong(Local.Bytes, Bytes.Bytes, Hub.to_hub, Local.Bytes{a, Tree.reify(U32, t)}, Local.Bytes{b, Tree.reify(U32, u)},
    Reverse.bytes_ext(a, Tree.reify(U32, t), b, Tree.reify(U32, u), ca, cb, lim, ha, hb, hu, e))

def window_left_text(+s: String, +r: String, +i: Nat, +m: Nat, room: MNat.le(Nat.add(i, m), String.length(s))) ->
    {Model.take_s(m, Lane.drop_s(i, s ++ r)) == Model.take_s(m, Lane.drop_s(i, s)) : String}:
  +l = String.length(s)
  %Model.take_append_len(s, r) :
    {Model.take_s(m, Lane.drop_s(i, s ++ r)) == Model.take_s(m, Lane.drop_s(i, _)) : String}
  Equal.sym(String, Model.take_s(m, Lane.drop_s(i, Model.take_s(l, s ++ r))), Model.take_s(m, Lane.drop_s(i, s ++ r)),
    Slice.window_prefix(i, m, l, s ++ r, room))

def window_left(+a: U32, +t: Tree.Tree<U32>, +n: U32, +p: Tree.Tree<U32>, +r: String, +i: U32, +m: U32, +lim: Nat,
    +ca: Wire.Canon(a, t), +cn: Wire.Canon(n, p), +ha: Wire.Bounded(a, lim), +hn: Wire.Bounded(n, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)),
    +e: {Wire.text(n, p) == Wire.text(a, t) ++ r : String}, room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(m)), U32.to_nat(a))) ->
    {part(n, p, i, m) == part(a, t, i, m) : Bytes.Bytes}:
  +a1 = Slice.slice_count(i, m, a)
  +n1 = Slice.slice_count(i, m, n)
  +t1 = Slice.slice_tree(i, m, a, t)
  +p1 = Slice.slice_tree(i, m, n, p)
  +s = Wire.text(a, t)
  +j = U32.to_nat(i)
  +k = U32.to_nat(m)
  +inside : MNat.le(Nat.add(j, k), String.length(s)) = (
    %Equal.sym(Nat, String.length(s), U32.to_nat(a), Wire.length(a, t, lim, ca, ha, hu)) : MNat.le(Nat.add(j, k), _)
    room)
  +txt : {Wire.text(n1, p1) == Wire.text(a1, t1) : String} = (
    %Equal.sym(String, Wire.text(n1, p1), Model.take_s(k, Lane.drop_s(j, Wire.text(n, p))), window(n, p, i, m, lim, cn, hn, hu)) : {_ == Wire.text(a1, t1) : String}
    %Equal.sym(String, Wire.text(a1, t1), Model.take_s(k, Lane.drop_s(j, s)), window(a, t, i, m, lim, ca, ha, hu)) :
      {Model.take_s(k, Lane.drop_s(j, Wire.text(n, p))) == _ : String}
    %Equal.sym(String, Wire.text(n, p), s ++ r, e) : {Model.take_s(k, Lane.drop_s(j, _)) == Model.take_s(k, Lane.drop_s(j, s)) : String}
    window_left_text(s, r, j, k, inside))
  same_bytes(n1, p1, a1, t1, lim, Slice.slice_canonical.tree(n, p, i, m, cn, lim, hn, hu),
    Slice.slice_canonical.tree(a, t, i, m, ca, lim, ha, hu), shrink(n1, n, lim, slice_le(n, i, m), hn),
    shrink(a1, a, lim, slice_le(a, i, m), ha), hu, txt)

def suffix(+n: U32, +t: Tree.Tree<U32>, +i: U32) -> Bytes.Bytes:
  part(n, t, i, U32.sub(n, i))

def suffix_bridge(+n: U32, +t: Tree.Tree<U32>, +i: U32) ->
    {Bytes.slice(Head.buf(n, t), i, U32.sub(n, i)) == (Head.buf(n, t), suffix(n, t, i)) : Bytes.Bytes & Bytes.Bytes}:
  Hub.slice_bridge(n, t, i, U32.sub(n, i))

def suffix_text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +lim: Nat, +c: Wire.Canon(n, t), +h: Wire.Bounded(n, lim), +u: MNat.le(lim, Lemmas.pow2(32n)),
    room: MNat.le(U32.to_nat(i), U32.to_nat(n))) ->
    {Bytes.to_string(suffix(n, t, i)) == Lane.drop_s(U32.to_nat(i), Wire.text(n, t)) : String}:
  +j = U32.to_nat(i)
  +m = U32.sub(n, i)
  +s = Wire.text(n, t)
  +r = Lane.drop_s(j, s)
  +e : {String.length(r) == U32.to_nat(m) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(m), Nat.sub(U32.to_nat(n), j), Lemmas.u32_sub_nat(n, i, room)) : {String.length(r) == _ : Nat}
    %Wire.length(n, t, lim, c, h, u) : {String.length(r) == Nat.sub(_, j) : Nat}
    Model.length_drop(j, s))
  %Equal.sym(String, Bytes.to_string(suffix(n, t, i)), Model.take_s(U32.to_nat(m), r), window(n, t, i, m, lim, c, h, u)) :
    {_ == r : String}
  %e : {Model.take_s(_, r) == r : String}
  Model.take_past(String.length(r), r, MNat.le_refl(String.length(r)))

def drop_left(+s: String, +r: String, +i: Nat, room: MNat.le(i, String.length(s))) ->
    {Lane.drop_s(i, s ++ r) == Lane.drop_s(i, s) ++ r : String}:
  %Equal.sym(String, Lane.drop_s(i, s ++ r), Lane.drop_s(i, s) ++ Lane.drop_s(Nat.sub(i, String.length(s)), r), Model.drop_append(i, s, r)) :
    {_ == Lane.drop_s(i, s) ++ r : String}
  %Equal.sym(Nat, Nat.sub(i, String.length(s)), 0n, MNat.sub_eq_zero_of_le(i, String.length(s), room)) :
    {Lane.drop_s(i, s) ++ Lane.drop_s(_, r) == Lane.drop_s(i, s) ++ r : String}
  {==}

def suffix_left_of(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +n: U32, +p: Tree.Tree<U32>, +i: U32, +lim: Nat,
    +ca: Wire.Canon(a, t), +cn: Wire.Canon(n, p), +ha: Wire.Bounded(a, lim), +hn: Wire.Bounded(n, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)),
    +e: {Wire.text(n, p) == Wire.text(a, t) ++ Wire.text(b, u) : String},
    +left: MNat.le(U32.to_nat(i), U32.to_nat(a)), right: MNat.le(U32.to_nat(i), U32.to_nat(n)), +sb: SumBound(Slice.slice_count(i, U32.sub(a, i), a), b, lim),
    facts: AppendFacts(Slice.slice_count(i, U32.sub(a, i), a), Slice.slice_tree(i, U32.sub(a, i), a, t), b, u)) ->
    {suffix(n, p, i) == Bytes.append(suffix(a, t, i), Head.buf(b, u)) : Bytes.Bytes}:
  (parts, canon) = facts
  +a1 = Slice.slice_count(i, U32.sub(a, i), a)
  +n1 = Slice.slice_count(i, U32.sub(n, i), n)
  +t1 = Slice.slice_tree(i, U32.sub(a, i), a, t)
  +p1 = Slice.slice_tree(i, U32.sub(n, i), n, p)
  +c1 = U32.add(a1, b)
  +c2 = Packed.append(a1, t1, b, u)
  +j = U32.to_nat(i)
  +s = Wire.text(a, t)
  +r = Wire.text(b, u)
  +room : MNat.le(j, String.length(s)) = (
    %Equal.sym(Nat, String.length(s), U32.to_nat(a), Wire.length(a, t, lim, ca, ha, hu)) : MNat.le(j, _)
    left)
  +txt : {Wire.text(n1, p1) == Wire.text(c1, c2) : String} = (
    %Equal.sym(String, Wire.text(n1, p1), Lane.drop_s(j, Wire.text(n, p)), suffix_text(n, p, i, lim, cn, hn, hu, right)) : {_ == Wire.text(c1, c2) : String}
    %Equal.sym(String, Wire.text(n, p), s ++ r, e) : {Lane.drop_s(j, _) == Wire.text(c1, c2) : String}
    %Equal.sym(String, Wire.text(c1, c2), Wire.text(a1, t1) ++ r, parts) : {Lane.drop_s(j, s ++ r) == _ : String}
    %Equal.sym(String, Wire.text(a1, t1), Lane.drop_s(j, s), suffix_text(a, t, i, lim, ca, ha, hu, left)) :
      {Lane.drop_s(j, s ++ r) == _ ++ r : String}
    drop_left(s, r, j, room))
  %Equal.sym(Bytes.Bytes, Bytes.append(suffix(a, t, i), Head.buf(b, u)), Head.buf(c1, c2), Hub.append_bridge(a1, t1, b, u)) :
    {suffix(n, p, i) == _ : Bytes.Bytes}
  same_bytes(n1, p1, c1, c2, lim, Slice.slice_canonical.tree(n, p, i, U32.sub(n, i), cn, lim, hn, hu), canon,
    shrink(n1, n, lim, slice_le(n, i, U32.sub(n, i)), hn), append_bound(a1, b, lim, sb, hu), hu, txt)

def suffix_left(+a: U32, +t: Tree.Tree<U32>, +b: U32, +u: Tree.Tree<U32>, +i: U32, +lim: Nat,
    +ca: Wire.Canon(a, t), cb: Wire.Canon(b, u), cn: Wire.Canon(U32.add(a, b), Packed.append(a, t, b, u)), +ha: Wire.Bounded(a, lim),
    +sum_room: SumBound(a, b, lim), +hu: MNat.le(lim, Lemmas.pow2(32n)), e: {Wire.text(U32.add(a, b), Packed.append(a, t, b, u)) == Wire.text(a, t) ++ Wire.text(b, u) : String},
    +left: MNat.le(U32.to_nat(i), U32.to_nat(a))) ->
    {suffix(U32.add(a, b), Packed.append(a, t, b, u), i) == Bytes.append(suffix(a, t, i), Head.buf(b, u)) : Bytes.Bytes}:
  +a1 = Slice.slice_count(i, U32.sub(a, i), a)
  +t1 = Slice.slice_tree(i, U32.sub(a, i), a, t)
  +before = Nat.add(U32.to_nat(a1), U32.to_nat(b))
  +after = Nat.add(U32.to_nat(a), U32.to_nat(b))
  +n = U32.add(a, b)
  +sb : SumBound(a1, b, lim) = MNat.lt_of_le_of_lt(Nat.add(before, 3n), Nat.add(after, 3n), lim,
    MNat.add_le_add_right(before, after, 3n, MNat.add_le_add_right(U32.to_nat(a1), U32.to_nat(a), U32.to_nat(b), slice_le(a, i, U32.sub(a, i)))), sum_room)
  +right = MNat.le_trans(U32.to_nat(i), U32.to_nat(a), U32.to_nat(n), left, left_le(a, b, lim, sum_room, hu))
  suffix_left_of(a, t, b, u, n, Packed.append(a, t, b, u), i, lim, ca, cn, ha, append_bound(a, b, lim, sum_room, hu), hu, e, left, right, sb,
    append_facts(a1, t1, b, u, lim, Slice.slice_canonical.tree(a, t, i, U32.sub(a, i), ca, lim, ha, hu), cb, sb, hu))
