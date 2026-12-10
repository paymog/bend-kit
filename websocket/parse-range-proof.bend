import Base
import ./parse-prefix-proof.bend as Prefix
import ./parse-view-proof.bend as View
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

def range.view(k: Nat, +n: U32, +t: Tree.Tree<U32>, +i: U32, +s: String, +lim: Nat, +c: View.Canon(n, t), +b: View.Bounded(n, lim),
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +suff: {Lane.drop_s(U32.to_nat(i), View.text(n, t)) == s : String},
    +room: MNat.le(Nat.add(k, U32.to_nat(i)), U32.to_nat(n))) ->
    {Prefix.range(k, t, i) == List.take(&2, U32, View.octets(s), k) : List<&2, U32>}:
  match k s:
    case 0n SNil{}:
      {==}
    case 0n SCon{Chr{x}, r}:
      {==}
    case 1n+ +p SNil{}:
      +positive = suffix.room(View.text(n, t), U32.to_nat(i), U32.to_nat(n), bytes.length(n, t, lim, c, b, wide), Prefix.step.room(p, n, i, room))
      +no : {False{} == True{} : Bool} = (%suff : MNat.le(1n, List.length(&2, U32, View.octets(_))); positive)
      Empty.absurd({Prefix.range(1n+p, t, i) == Nil{} : List<&2, U32>}, MBool.false_ne_true()(no))
    case 1n+ +p SCon{Chr{+x}, +r}:
      +at = U32.to_nat(i)
      +next = U32.add(i, 1)
      +e0 = Prefix.step.room(p, n, i, room)
      +step = Prefix.step.index(n, i, e0)
      +h = View.octet(n, t, i, lim, c, b, wide, MNat.lt_of_succ_le(at, U32.to_nat(n), e0))
      +eq : {Packed.peek(t, i) == x : U32} = (
        %suff : {Packed.peek(t, i) == Model.byte_at(_, 0n) : U32}
        %Model.byte_at_drop(at, View.text(n, t)) : {Packed.peek(t, i) == _ : U32}
        h)
      %Equal.sym(U32, Packed.peek(t, i), x, eq) : {Con{_, Prefix.range(p, t, next)} == Con{x, List.take(&2, U32, View.octets(r), p)} : List<&2, U32>}
      %range.view(p, n, t, next, r, lim, c, b, wide, drop.next(i, View.text(n, t), r, x, step, suff), Prefix.next.room(p, n, i, room, step)) :
        {Con{x, Prefix.range(p, t, next)} == Con{x, _} : List<&2, U32>}
      {==}
