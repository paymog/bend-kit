import Base
import ./parse-prefix-proof.bend as Prefix
import ./parse-view-proof.bend as View
import ./parse-window-proof.bend as Window
import ../bits/array-proof.bend as Bound
import ../bytes/bytes.bend as Local
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/from-pad-proof.bend as Pad
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/list.bend as MList

def bytes.length(+n: U32, +t: Tree.Tree<U32>, +limit: Nat, +c: View.Canon(n, t), +b: View.Bounded(n, limit), +wide: MNat.le(limit, Lemmas.pow2(32n))) ->
    {List.length(&2, U32, View.byte_view(View.buf(n, t))) == U32.to_nat(n) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, View.byte_view(View.buf(n, t))), String.length(View.text(n, t)), U32.to_nat(n),
    View.octets.length(View.text(n, t)), View.length(n, t, limit, c, b, wide))

def suffix.room(+s: String, +at: Nat, +n: Nat, sz: {List.length(&2, U32, View.octets(s)) == n : Nat}, h: MNat.le(1n+at, n)) ->
    MNat.le(1n, List.length(&2, U32, View.octets(Lane.drop_s(at, s)))):
  +xs = View.octets(s)
  %Equal.sym(List<&2, U32>, View.octets(Lane.drop_s(at, s)), List.drop(&2, U32, xs, at), View.octets.drop(at, s)) : MNat.le(1n, List.length(&2, U32, _))
  %MList.length_drop_sym(&2, U32, xs, at) : MNat.le(1n, _)
  %Equal.sym(Nat, List.length(&2, U32, xs), n, sz) : MNat.le(1n, Nat.sub(_, at))
  %MNat.add_sub_cancel(1n, at) : MNat.le(_, Nat.sub(n, at))
  MNat.sub_le_sub_right(1n+at, n, h, at)

def drop.next(+i: U32, +s: String, +tail: String, +c: U32, step: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat},
    suff: {Lane.drop_s(U32.to_nat(i), s) == SCon{Chr{c}, tail} : String}) ->
    {Lane.drop_s(U32.to_nat(U32.add(i, 1)), s) == tail : String}:
  +at = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), Nat.add(at, 1n), Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+at, Nat.add(at, 1n), step, MNat.add_comm(1n, at))) :
    {Lane.drop_s(_, s) == tail : String}
  %Equal.sym(String, Lane.drop_s(Nat.add(at, 1n), s), Lane.drop_s(1n, Lane.drop_s(at, s)), Pad.drop_add(at, 1n, s)) : {_ == tail : String}
  %Equal.sym(String, Lane.drop_s(at, s), SCon{Chr{c}, tail}, suff) : {Lane.drop_s(1n, _) == tail : String}
  {==}

def range.shape(k: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +s: String, +lim: Nat, +b: View.Bounded(n, lim),
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +suff: {Lane.drop_s(U32.to_nat(i), View.text(n, t)) == s : String},
    +room: MNat.le(Nat.add(k, U32.to_nat(i)), U32.to_nat(n)), +length: {List.length(&2, U32, View.byte_view(View.buf(n, t))) == U32.to_nat(n) : Nat},
    sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)) & Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t))) ->
    {Prefix.range(k, t, i) == List.take(&2, U32, View.octets(s), k) : List<&2, U32>}:
  match k s sh:
    case 0n SNil{} _:
      {==}
    case 0n SCon{Chr{x}, r} _:
      {==}
    case 1n+ +p SNil{} _:
      +positive = suffix.room(View.text(n, t), U32.to_nat(i), U32.to_nat(n), length, Prefix.step.room(p, n, i, room))
      +no : {False{} == True{} : Bool} = (%suff : MNat.le(1n, List.length(&2, U32, View.octets(_))); positive)
      Empty.absurd({Prefix.range(1n+p, t, i) == Nil{} : List<&2, U32>}, MBool.false_ne_true()(no))
    case 1n+ +p SCon{Chr{+x}, +r} Tuple{front, back}:
      +at = U32.to_nat(i)
      +next = U32.add(i, 1)
      +e0 = Prefix.step.room(p, n, i, room)
      +step = Prefix.step.index(n, i, e0)
      +d = Local.depth(Local.words(n))
      +h = View.octet.shape(n, t, i, lim, Bound.shape_copy(d, Packed.as_bits(t), front), b, wide, MNat.lt_of_succ_le(at, U32.to_nat(n), e0))
      +eq : {Packed.peek(t, i) == x : U32} = (
        %suff : {Packed.peek(t, i) == Model.byte_at(_, 0n) : U32}
        %Model.byte_at_drop(at, View.text(n, t)) : {Packed.peek(t, i) == _ : U32}
        h)
      %Equal.sym(U32, Packed.peek(t, i), x, eq) : {Con{_, Prefix.range(p, t, next)} == Con{x, List.take(&2, U32, View.octets(r), p)} : List<&2, U32>}
      %range.shape(p, n, t, next, r, lim, b, wide, drop.next(i, View.text(n, t), r, x, step, suff), Prefix.next.room(p, n, i, room, step), length, Bound.shape_copy(d, Packed.as_bits(t), back)) :
        {Con{x, Prefix.range(p, t, next)} == Con{x, _} : List<&2, U32>}
      {==}

def range.view(+k: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +s: String, +lim: Nat, +c: View.Canon(n, t), +b: View.Bounded(n, lim),
    +wide: MNat.le(lim, Lemmas.pow2(32n)), suff: {Lane.drop_s(U32.to_nat(i), View.text(n, t)) == s : String},
    room: MNat.le(Nat.add(k, U32.to_nat(i)), U32.to_nat(n))) ->
    {Prefix.range(k, t, i) == List.take(&2, U32, View.octets(s), k) : List<&2, U32>}:
  range.shape(k, n, t, i, s, lim, b, wide, suff, room, bytes.length(n, t, lim, c, b, wide),
    Bound.shape_copy(Local.depth(Local.words(n)), Packed.as_bits(t), View.shape(n, t, c)))

def full.of(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)),
    +sz: {List.length(&2, U32, View.byte_view(View.buf(n, t))) == U32.to_nat(n) : Nat},
    sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)) & Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t))) ->
    {Prefix.range(U32.to_nat(n), t, 0) == View.byte_view(View.buf(n, t)) : List<&2, U32>}:
  +k = U32.to_nat(n)
  +xs = View.byte_view(View.buf(n, t))
  +h : MNat.le(Nat.add(k, 0n), k) = (%MNat.add_zero_sym(k) : MNat.le(_, k); MNat.le_refl(k))
  %Equal.sym(List<&2, U32>, Prefix.range(k, t, 0), List.take(&2, U32, xs, k),
    range.shape(k, n, t, 0, View.text(n, t), lim, b, wide, {==}, h, sz, sh)) : {_ == xs : List<&2, U32>}
  Window.take_all(k, xs, (%Equal.sym(Nat, List.length(&2, U32, xs), k, sz) : MNat.le(_, k); MNat.le_refl(k)))

def full.shaped(+n: U32, +t: Tree.Tree<U32>, +lim: Nat, +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)),
    sh: Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t)) & Bound.shape(Local.depth(Local.words(n)), Packed.as_bits(t))) ->
    {Prefix.range(U32.to_nat(n), t, 0) == View.byte_view(View.buf(n, t)) : List<&2, U32>}:
  (len, bytes) = sh
  +d = Local.depth(Local.words(n))
  +xs = View.byte_view(View.buf(n, t))
  +s = View.text(n, t)
  +e = Equal.trans(Nat, List.length(&2, U32, xs), String.length(s), U32.to_nat(n), View.octets.length(s), View.length.shape(n, t, lim, Bound.shape_copy(d, Packed.as_bits(t), len), b, wide))
  full.of(n, t, lim, b, wide, e, Bound.shape_copy(d, Packed.as_bits(t), bytes))
