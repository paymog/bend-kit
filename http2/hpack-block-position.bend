import Base
import ./hpack-integer-wire.bend as Int
import ./hpack-representation-wire.bend as Tag
import ./hpack-tag-window.bend as Window
import ./hpack-literal-round.bend as Literal
import ./frame-bytes-proof.bend as Wire
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/u32.bend as MU32

def positive.int(small: Bool, +p: U32, +m: U32, +v: U32) -> MNat.lt(0n, String.length(Int.text(small, p, m, v))):
  match small:
    case True{}: {==}
    case False{}: {==}

def positive(+tag: Tag.Tag, +v: U32) -> MNat.lt(0n, String.length(Tag.text(tag, v))):
  positive.int(Tag.small(tag, v), Tag.prefix(tag), Tag.mask(tag), v)

def positive.append(+a: String, +b: String, h: MNat.lt(0n, String.length(a))) -> MNat.lt(0n, String.length(a ++ b)):
  %Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)) : MNat.lt(0n, _)
  MNat.lt_of_lt_of_le(0n, String.length(a), Nat.add(String.length(a), String.length(b)), h, MNat.le_add_right(String.length(a), String.length(b)))

def left.shorter(+a: Nat, b: Nat, positive: MNat.lt(0n, b)) -> MNat.lt(a, Nat.add(a, b)):
  match b:
    case 0n:
      Empty.absurd(MNat.lt(a, Nat.add(a, 0n)), MBool.false_ne_true()(positive))
    case 1n+ +k:
      %Equal.sym(Nat, Nat.add(a, 1n+k), 1n+Nat.add(a, k), MNat.add_succ(a, k)) : MNat.lt(a, _)
      MNat.lt_succ_of_le(a, Nat.add(a, k), MNat.le_add_right(a, k))

def inside(+i: U32, +n: U32, +before: String, +after: String, start: {U32.to_nat(i) == String.length(before) : Nat},
    size: {String.length(before ++ after) == U32.to_nat(n) : Nat}, more: MNat.lt(0n, String.length(after))) -> MNat.lt(U32.to_nat(i), U32.to_nat(n)):
  %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : MNat.lt(_, U32.to_nat(n))
  %size : MNat.lt(String.length(before), _)
  %Equal.sym(Nat, String.length(before ++ after), Nat.add(String.length(before), String.length(after)), Packed.length_append(before, after)) : MNat.lt(String.length(before), _)
  left.shorter(String.length(before), String.length(after), more)

def nonend(+i: U32, +n: U32, +t: Tree.Tree<U32>, +before: String, +after: String,
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    start: {U32.to_nat(i) == String.length(before) : Nat}, span: {Wire.text(n, t) == before ++ after : String}, more: MNat.lt(0n, String.length(after))) ->
    {U32.is_eq(i, n) == False{} : Bool}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(n)
  %Equal.sym(Bool, U32.is_eq(i, n), Nat.is_eq(a, b), Lemmas.u32_is_eq_nat(i, n)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), MNat.is_eq_comm(a, b)) : {_ == False{} : Bool}
  Packed.nat_eq_false_gt(a, b, inside(i, n, before, after, start, Literal.span.length(n, t, before ++ after, span, total), more))

def end(+i: U32, +n: U32, +t: Tree.Tree<U32>, +before: String,
    total: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat},
    start: {U32.to_nat(i) == String.length(before) : Nat}, span: {Wire.text(n, t) == before ++ SNil{} : String}) ->
    {U32.is_eq(i, n) == True{} : Bool}:
  +size : {String.length(before ++ SNil{}) == U32.to_nat(n) : Nat} = Literal.span.length(n, t, before ++ SNil{}, span, total)
  +stop : {U32.to_nat(i) == U32.to_nat(n) : Nat} = (
    %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : {_ == U32.to_nat(n) : Nat}
    %Packed.append_nil(before) : {String.length(_) == U32.to_nat(n) : Nat}
    size)
  %Equal.sym(U32, i, n, MU32.u32_to_nat_inj(i, n, stop)) : {U32.is_eq(_, n) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, n), Nat.is_eq(U32.to_nat(n), U32.to_nat(n)), Lemmas.u32_is_eq_nat(n, n)) : {_ == True{} : Bool}
  MNat.is_eq_refl(U32.to_nat(n))
