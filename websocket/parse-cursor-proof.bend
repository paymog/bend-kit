import Base
import ./pure.bend as WS
import ./parse-prefix-proof.bend as Prefix
import ./parse-range-proof.bend as Range
import ./parse-view-proof.bend as View
import ./parse-window-proof.bend as Window
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/u32.bend as MU32
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

def cursor(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32) -> Bytes.Cursor:
  Bytes.Cursor{View.buf(n, t), pos, start, end}

def Span(+n: U32, +pos: U32, +end: U32) -> Data:
  +Sigma<MNat.le(U32.to_nat(pos), U32.to_nat(end)), _ => MNat.le(U32.to_nat(end), U32.to_nat(n))>

def size(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32, +lim: Nat, +c: View.Canon(n, t), +b: View.Bounded(n, lim),
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +bounds: Span(n, pos, end)) ->
    {List.length(&2, U32, View.cursor_view(cursor(n, t, pos, start, end))) == U32.to_nat(U32.sub(end, pos)) : Nat}:
  (lo, hi) = bounds
  +xs = View.byte_view(View.buf(n, t))
  +at = U32.to_nat(pos)
  +upto = U32.to_nat(end)
  +ys = List.take(&2, U32, xs, upto)
  %MList.length_drop_sym(&2, U32, ys, at) : {_ == U32.to_nat(U32.sub(end, pos)) : Nat}
  %Equal.sym(Nat, List.length(&2, U32, ys), upto, Window.cap_length(upto, U32.to_nat(n), xs, Range.bytes.length(n, t, lim, c, b, wide), hi)) :
    {Nat.sub(_, at) == U32.to_nat(U32.sub(end, pos)) : Nat}
  Equal.sym(Nat, U32.to_nat(U32.sub(end, pos)), Nat.sub(upto, at), Lemmas.u32_sub_nat(end, pos, lo))

def min.def(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{x} U32{y}: {==}

def min.nat(+s: U32) -> {U32.is_lt(14, s) == Nat.is_lt(14n, U32.to_nat(s)) : Bool}:
  %Equal.sym(Cmp, U32.cmp(14, s), Nat.cmp(14n, U32.to_nat(s)), MU32.u32_cmp_to_nat(14, s)) : {Cmp.is_lt(_) == Nat.is_lt(14n, U32.to_nat(s)) : Bool}
  {==}

def min.le.if(c: Bool, +s: U32, e: {Nat.is_lt(14n, U32.to_nat(s)) == c : Bool}) ->
    MNat.le(U32.to_nat(Bool.pick(U32, c, 14, s)), U32.to_nat(s)):
  match c:
    case True{}:
      MNat.le_of_lt(14n, U32.to_nat(s), e)
    case False{}:
      MNat.le_refl(U32.to_nat(s))

def min.le(+s: U32) -> MNat.le(U32.to_nat(U32.min(14, s)), U32.to_nat(s)):
  %Equal.sym(U32, U32.min(14, s), Bool.pick(U32, U32.is_lt(14, s), 14, s), min.def(14, s)) : MNat.le(U32.to_nat(_), U32.to_nat(s))
  %Equal.sym(Bool, U32.is_lt(14, s), Nat.is_lt(14n, U32.to_nat(s)), min.nat(s)) : MNat.le(U32.to_nat(Bool.pick(U32, _, 14, s)), U32.to_nat(s))
  min.le.if(Nat.is_lt(14n, U32.to_nat(s)), s, {==})

def min.take.if(c: Bool, +s: U32, +xs: List<&2, U32>, e: {Nat.is_lt(14n, U32.to_nat(s)) == c : Bool}) ->
    {List.take(&2, U32, xs, U32.to_nat(Bool.pick(U32, c, 14, s))) == List.take(&2, U32, List.take(&2, U32, xs, U32.to_nat(s)), 14n) : List<&2, U32>}:
  match c:
    case True{}:
      Equal.sym(List<&2, U32>, List.take(&2, U32, List.take(&2, U32, xs, U32.to_nat(s)), 14n), List.take(&2, U32, xs, 14n), Window.take_nested(14n, U32.to_nat(s), xs, MNat.le_of_lt(14n, U32.to_nat(s), e)))
    case False{}:
      Equal.sym(List<&2, U32>, List.take(&2, U32, List.take(&2, U32, xs, U32.to_nat(s)), 14n), List.take(&2, U32, xs, U32.to_nat(s)), Window.take_past(14n, U32.to_nat(s), xs, MNat.le_of_not_lt(14n, U32.to_nat(s), e)))

def min.take(+s: U32, +xs: List<&2, U32>) ->
    {List.take(&2, U32, xs, U32.to_nat(U32.min(14, s))) == List.take(&2, U32, List.take(&2, U32, xs, U32.to_nat(s)), 14n) : List<&2, U32>}:
  +result = List.take(&2, U32, List.take(&2, U32, xs, U32.to_nat(s)), 14n)
  %Equal.sym(U32, U32.min(14, s), Bool.pick(U32, U32.is_lt(14, s), 14, s), min.def(14, s)) : {List.take(&2, U32, xs, U32.to_nat(_)) == result : List<&2, U32>}
  %Equal.sym(Bool, U32.is_lt(14, s), Nat.is_lt(14n, U32.to_nat(s)), min.nat(s)) : {List.take(&2, U32, xs, U32.to_nat(Bool.pick(U32, _, 14, s))) == result : List<&2, U32>}
  min.take.if(Nat.is_lt(14n, U32.to_nat(s)), s, xs, {==})

def room(+k: Nat, +pos: U32, +end: U32, +n: U32, +bounds: Span(n, pos, end), h: MNat.le(k, U32.to_nat(U32.sub(end, pos)))) ->
    MNat.le(Nat.add(k, U32.to_nat(pos)), U32.to_nat(n)):
  (lo, hi) = bounds
  +a = U32.to_nat(pos)
  +z = U32.to_nat(end)
  +tail = Nat.sub(z, a)
  +h1 : MNat.le(k, tail) = (%Lemmas.u32_sub_nat(end, pos, lo) : MNat.le(k, _); h)
  +h2 : MNat.le(Nat.add(k, a), z) = (%MNat.sub_add_cancel(z, a, lo) : MNat.le(Nat.add(k, a), _); MNat.add_le_add_right(k, tail, a, h1))
  MNat.le_trans(Nat.add(k, a), z, U32.to_nat(n), h2, hi)

def span.window(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32, bounds: Span(n, pos, end)) ->
    {View.cursor_view(cursor(n, t, pos, start, end)) == List.take(&2, U32, List.drop(&2, U32, View.byte_view(View.buf(n, t)), U32.to_nat(pos)), U32.to_nat(U32.sub(end, pos))) : List<&2, U32>}:
  (lo, hi) = bounds
  +xs = View.byte_view(View.buf(n, t))
  +at = U32.to_nat(pos)
  +fin = U32.to_nat(end)
  %Equal.sym(Nat, U32.to_nat(U32.sub(end, pos)), Nat.sub(fin, at), Lemmas.u32_sub_nat(end, pos, lo)) :
    {List.drop(&2, U32, List.take(&2, U32, xs, fin), at) == List.take(&2, U32, List.drop(&2, U32, xs, at), _) : List<&2, U32>}
  Window.drop_window(at, fin, xs)

def header_octets(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32, +lim: Nat,
    +c: View.Canon(n, t), +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)), +bounds: Span(n, pos, end)) ->
    {WS.bytes.prefix(cursor(n, t, pos, start, end)) == (cursor(n, t, pos, start, end), List.take(&2, U32, View.cursor_view(cursor(n, t, pos, start, end)), 14n)) : Bytes.Cursor & List<&2, U32>}:
  +span = U32.sub(end, pos)
  +k = U32.to_nat(U32.min(14, span))
  +s = View.text(n, t)
  +all = View.octets(s)
  +at = U32.to_nat(pos)
  +tail = List.drop(&2, U32, all, at)
  -curs = cursor(n, t, pos, start, end)
  +room = room(k, pos, end, n, bounds, min.le(span))
  +range = Range.range.view(k, n, t, pos, Lane.drop_s(at, s), lim, c, b, wide, {==}, room)
  -got = WS.bytes.prefix.go(k, Bytes.get(View.buf(n, t), pos), pos)
  -seen : Bytes.Bytes & List<&2, U32> = (View.buf(n, t), Prefix.range(k, t, pos))
  %Equal.sym(Bytes.Bytes & List<&2, U32>, got, seen, Prefix.read(k, n, t, pos, room)) :
    {WS.bytes.prefix.back(pos, start, end, _) == (curs, List.take(&2, U32, View.cursor_view(curs), 14n)) : Bytes.Cursor & List<&2, U32>}
  %Equal.sym(List<&2, U32>, Prefix.range(k, t, pos), List.take(&2, U32, View.octets(Lane.drop_s(at, s)), k), range) :
    {(curs, _) == (curs, List.take(&2, U32, View.cursor_view(curs), 14n)) : Bytes.Cursor & List<&2, U32>}
  %Equal.sym(List<&2, U32>, View.octets(Lane.drop_s(at, s)), tail, View.octets.drop(at, s)) :
    {(curs, List.take(&2, U32, _, k)) == (curs, List.take(&2, U32, View.cursor_view(curs), 14n)) : Bytes.Cursor & List<&2, U32>}
  %Equal.sym(List<&2, U32>, View.cursor_view(curs), List.take(&2, U32, tail, U32.to_nat(span)), span.window(n, t, pos, start, end, bounds)) :
    {(curs, List.take(&2, U32, tail, k)) == (curs, List.take(&2, U32, _, 14n)) : Bytes.Cursor & List<&2, U32>}
  Equal.cong(List<&2, U32>, Bytes.Cursor & List<&2, U32>, ys => (cursor(n, t, pos, start, end), ys), List.take(&2, U32, tail, k), List.take(&2, U32, List.take(&2, U32, tail, U32.to_nat(span)), 14n), min.take(span, tail))
