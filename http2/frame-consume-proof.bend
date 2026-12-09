import Base
import ./http2.bend as H
import ./frame-header-proof.bend as Head
import ./frame-window-proof.bend as Window
import ../bytes/copy-model.bend as Copy
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def advance(d: H.Decode, tail: Bytes.Bytes, full: H.Decode) -> H.Decode:
  match d:
    case H.Need{_}:
      full
    case H.Bad{e}:
      H.Bad{e}
    case H.Got{f, rest}:
      H.Got{f, Bytes.append(rest, tail)}

def enough(+n: U32, +len: U32, room: MNat.le(9n, U32.to_nat(n))) ->
    {U32.is_le(len, U32.sub(n, 9)) == Nat.is_le(9n+U32.to_nat(len), U32.to_nat(n)) : Bool}:
  +h : {U32.is_le(9, n) == True{} : Bool} = (
    %Equal.sym(Bool, U32.is_le(9, n), Nat.is_le(9n, U32.to_nat(n)), Lemmas.u32_is_le_nat(9, n)) : {_ == True{} : Bool}
    room)
  %h :
    {Bool.and(_, U32.is_le(len, U32.sub(n, 9))) == Nat.is_le(9n+U32.to_nat(len), U32.to_nat(n)) : Bool}
  %MNat.add_comm(U32.to_nat(len), 9n) : {Bool.and(U32.is_le(9, n), U32.is_le(len, U32.sub(n, 9))) == Nat.is_le(_, U32.to_nat(n)) : Bool}
  Lemmas.u32_fits_nat(n, len, 9)

def offset(+n: U32, +len: U32, h: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) -> {U32.to_nat(U32.add(len, 9)) == 9n+U32.to_nat(len) : Nat}:
  +l = U32.to_nat(len)
  +m = U32.to_nat(n)
  +room : MNat.le(Nat.add(l, U32.to_nat(9)), m) = (%MNat.add_comm(9n, l) : MNat.le(_, m); h)
  +bound : MNat.lt(Nat.add(l, U32.to_nat(9)), Lemmas.pow2(32n)) =
    MNat.lt_of_le_of_lt(Nat.add(l, U32.to_nat(9)), m, Lemmas.pow2(32n), room, Lemmas.u32_to_nat_lt(n))
  Equal.trans(Nat, U32.to_nat(U32.add(len, 9)), Nat.add(l, U32.to_nat(9)), 9n+l,
    Lemmas.u32_add_nat(len, 9, bound), MNat.add_comm(l, 9n))

def subtract_twice(+n: Nat, +a: Nat, +b: Nat, +al: MNat.le(a, n), +br: MNat.le(b, Nat.sub(n, a))) ->
    {Nat.sub(Nat.sub(n, a), b) == Nat.sub(n, Nat.add(a, b)) : Nat}:
  +r = Nat.sub(n, a)
  +rest = Nat.sub(r, b)
  +end : {Nat.add(Nat.add(a, b), rest) == n : Nat} = (
    %Equal.sym(Nat, Nat.add(Nat.add(a, b), rest), Nat.add(a, Nat.add(b, rest)), MNat.add_assoc(a, b, rest)) : {_ == n : Nat}
    %Equal.sym(Nat, Nat.add(b, rest), r, MNat.add_sub_of_le(b, r, br)) : {Nat.add(a, _) == n : Nat}
    MNat.add_sub_of_le(a, n, al))
  %end : {rest == Nat.sub(_, Nat.add(a, b)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), rest), Nat.add(rest, Nat.add(a, b)), MNat.add_comm(Nat.add(a, b), rest)) :
    {rest == Nat.sub(_, Nat.add(a, b)) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(rest, Nat.add(a, b)), Nat.add(a, b)), rest, MNat.add_sub_cancel(rest, Nat.add(a, b)))

def remaining(+n: U32, +len: U32, +h: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) ->
    {U32.sub(U32.sub(n, len), 9) == U32.sub(n, U32.add(len, 9)) : U32}:
  +l = U32.to_nat(len)
  +m = U32.to_nat(n)
  +o = U32.add(len, 9)
  +comm = MNat.add_comm(l, 9n)
  +add : MNat.le(Nat.add(l, 9n), m) = (%MNat.add_comm(9n, l) : MNat.le(_, m); h)
  +one = MNat.le_trans(l, Nat.add(l, 9n), m, MNat.le_add_right(l, 9n), add)
  +sub = Lemmas.u32_sub_nat(n, len, one)
  +two : MNat.le(9n, Nat.sub(m, l)) = Copy.le_sub_of_add_le(l, 9n, m, add)
  +u2 : MNat.le(9n, U32.to_nat(U32.sub(n, len))) = (
    %Equal.sym(Nat, U32.to_nat(U32.sub(n, len)), Nat.sub(m, l), sub) : MNat.le(9n, _)
    two)
  +o1 = offset(n, len, h)
  +le : MNat.le(U32.to_nat(o), m) = (%Equal.sym(Nat, U32.to_nat(o), 9n+l, o1) : MNat.le(_, m); h)
  Lemmas.u32_to_nat_inj(U32.sub(U32.sub(n, len), 9), U32.sub(n, o),
    (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(n, len), 9)), Nat.sub(U32.to_nat(U32.sub(n, len)), 9n), Lemmas.u32_sub_nat(U32.sub(n, len), 9, u2)) : {_ == U32.to_nat(U32.sub(n, o)) : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.sub(n, o)), Nat.sub(m, U32.to_nat(o)), Lemmas.u32_sub_nat(n, o, le)) : {Nat.sub(U32.to_nat(U32.sub(n, len)), 9n) == _ : Nat}
     %Equal.sym(Nat, U32.to_nat(U32.sub(n, len)), Nat.sub(m, l), sub) : {Nat.sub(_, 9n) == Nat.sub(m, U32.to_nat(o)) : Nat}
     %Equal.sym(Nat, U32.to_nat(o), 9n+l, o1) : {Nat.sub(Nat.sub(m, l), 9n) == Nat.sub(m, _) : Nat}
     %comm : {Nat.sub(Nat.sub(m, l), 9n) == Nat.sub(m, _) : Nat}
     subtract_twice(m, l, 9n, one, two)))

def finish(c: H.Checked, rest: Bytes.Bytes) -> H.Decode:
  match c:
    case H.Invalid{e}:
      H.Bad{e}
    case H.Valid{f}:
      H.Got{f, rest}

def finish_bridge(c: H.Checked, +n: U32, +t: Tree.Tree<U32>, +len: U32, h: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) ->
    {H.parse.result(c, Head.buf(n, t), len) == finish(c, Window.suffix(n, t, U32.add(len, 9))) : H.Decode}:
  match c:
    case H.Invalid{e}:
      {==}
    case H.Valid{f}:
      +i = U32.add(len, 9)
      %Equal.sym(U32, U32.sub(U32.sub(n, len), 9), U32.sub(n, i), remaining(n, len, h)) :
        {H.with_slice(H.Decode, Bytes.slice(Head.buf(n, t), i, _), _unused => tail => H.Got{f, tail}) == H.Got{f, Window.suffix(n, t, i)} : H.Decode}
      %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(Head.buf(n, t), i, U32.sub(n, i)), (Head.buf(n, t), Window.suffix(n, t, i)), Window.suffix_bridge(n, t, i)) :
        {H.with_slice(H.Decode, _, _unused => tail => H.Got{f, tail}) == H.Got{f, Window.suffix(n, t, i)} : H.Decode}
      {==}

def consume(+max: U32, +len: U32, +kind: U32, +flags: U32, +stream: U32, +n: U32, +t: Tree.Tree<U32>, h: MNat.le(9n+U32.to_nat(len), U32.to_nat(n))) ->
    {H.parse.payload(max, len, kind, flags, stream, Head.buf(n, t)) == finish(H.inspect(max, kind, flags, stream, Window.part(n, t, 9, len)), Window.suffix(n, t, U32.add(len, 9))) : H.Decode}:
  -b = Head.buf(n, t)
  -p = Window.part(n, t, 9, len)
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, Bytes.slice(b, 9, len), (b, p), Hub.slice_bridge(n, t, 9, len)) :
    {H.with_slice(H.Decode, _, b => payload => H.parse.result(H.inspect(max, kind, flags, stream, payload), b, len)) ==
      finish(H.inspect(max, kind, flags, stream, p), Window.suffix(n, t, U32.add(len, 9))) : H.Decode}
  finish_bridge(H.inspect(max, kind, flags, stream, Window.part(n, t, 9, len)), n, t, len, h)

def finish_extend(c: H.Checked, -rest: Bytes.Bytes, -tail: Bytes.Bytes, -full: H.Decode) ->
    {finish(c, Bytes.append(rest, tail)) == advance(finish(c, rest), tail, full) : H.Decode}:
  match c:
    case H.Invalid{_}:
      {==}
    case H.Valid{_}:
      {==}
