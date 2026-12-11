import Base
import ./pure.bend as WS
import ./parse-view-proof.bend as View
import ./parse-cursor-proof.bend as Cursor
import ./parse-window-proof.bend as Window
import ../bytes/hub-proof.bend as Hub
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import bend-mathlib@0.8.0.0/list.bend as MList

def after_cut(r: Bytes.Bytes & Bytes.Cursor) -> List<&2, U32> & List<&2, U32>:
  (p, s) = r
  (View.byte_view(p), View.cursor_view(s))

def cap.room(+k: Nat, a: Nat, u: Nat, h: MNat.le(Nat.add(a, k), u)) -> MNat.le(k, Nat.sub(u, a)):
  match a u:
    case 0n 0n:
      h
    case 0n 1n+v:
      h
    case 1n+p 0n:
      Empty.absurd(MNat.le(k, 0n), MBool.false_ne_true()(h))
    case 1n+p 1n+v:
      cap.room(k, p, v, h)

def window.payload(+xs: List<&2, U32>, +at: Nat, +end: Nat, +len: Nat, h: MNat.le(Nat.add(at, len), end)) ->
    {List.take(&2, U32, List.drop(&2, U32, xs, at), len) == List.take(&2, U32, List.drop(&2, U32, List.take(&2, U32, xs, end), at), len) : List<&2, U32>}:
  +tail = List.drop(&2, U32, xs, at)
  +sz = Nat.sub(end, at)
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, List.take(&2, U32, xs, end), at), List.take(&2, U32, tail, sz), Window.drop_window(at, end, xs)) :
    {List.take(&2, U32, tail, len) == List.take(&2, U32, _, len) : List<&2, U32>}
  Equal.sym(List<&2, U32>, List.take(&2, U32, List.take(&2, U32, tail, sz), len), List.take(&2, U32, tail, len), Window.take_nested(len, sz, tail, cap.room(len, at, end, h)))

def payload(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32, +hs: U32, +len: U32, +lim: Nat,
    +c: View.Canon(n, t), +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)),
    +at_exact: {U32.to_nat(U32.add(pos, hs)) == Nat.add(U32.to_nat(pos), U32.to_nat(hs)) : Nat},
    h: MNat.le(Nat.add(U32.to_nat(U32.add(pos, hs)), U32.to_nat(len)), U32.to_nat(end))) ->
    {View.byte_view(View.buf(Slice.slice_count(U32.add(pos, hs), len, n), Slice.slice_tree(U32.add(pos, hs), len, n, t))) ==
     List.take(&2, U32, List.drop(&2, U32, View.cursor_view(Cursor.cursor(n, t, pos, start, end)), U32.to_nat(hs)), U32.to_nat(len)) : List<&2, U32>}:
  +at = U32.add(pos, hs)
  +xs = View.byte_view(View.buf(n, t))
  +ys = List.take(&2, U32, xs, U32.to_nat(end))
  -slice = View.buf(Slice.slice_count(at, len, n), Slice.slice_tree(at, len, n, t))
  +left = List.take(&2, U32, List.drop(&2, U32, xs, U32.to_nat(at)), U32.to_nat(len))
  +e : {View.byte_view(slice) == left : List<&2, U32>} = (
    %Hub.slice_bridge(n, t, at, len) : {View.byte_view(Bytes.snd(_)) == left : List<&2, U32>}
    View.slice(n, t, at, len, lim, c, b, wide))
  %Equal.sym(List<&2, U32>, View.byte_view(slice), left, e) :
    {_ == List.take(&2, U32, List.drop(&2, U32, List.drop(&2, U32, ys, U32.to_nat(pos)), U32.to_nat(hs)), U32.to_nat(len)) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, ys, U32.to_nat(pos)), U32.to_nat(hs)), List.drop(&2, U32, ys, Nat.add(U32.to_nat(pos), U32.to_nat(hs))), MList.drop_drop(&2, U32, ys, U32.to_nat(pos), U32.to_nat(hs))) :
    {left == List.take(&2, U32, _, U32.to_nat(len)) : List<&2, U32>}
  %at_exact : {left == List.take(&2, U32, List.drop(&2, U32, ys, _), U32.to_nat(len)) : List<&2, U32>}
  window.payload(xs, U32.to_nat(at), U32.to_nat(end), U32.to_nat(len), h)

def rest(+xs: List<&2, U32>, +pos: Nat, +k: Nat, +next: Nat, e: {next == Nat.add(pos, k) : Nat}) ->
    {List.drop(&2, U32, xs, next) == List.drop(&2, U32, List.drop(&2, U32, xs, pos), k) : List<&2, U32>}:
  %Equal.sym(Nat, next, Nat.add(pos, k), e) : {List.drop(&2, U32, xs, _) == List.drop(&2, U32, List.drop(&2, U32, xs, pos), k) : List<&2, U32>}
  Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, xs, pos), k), List.drop(&2, U32, xs, Nat.add(pos, k)), MList.drop_drop(&2, U32, xs, pos, k))

def cut(+n: U32, +t: Tree.Tree<U32>, +pos: U32, +start: U32, +end: U32, +hs: U32, +len: U32, +lim: Nat,
    +c: View.Canon(n, t), +b: View.Bounded(n, lim), +wide: MNat.le(lim, Lemmas.pow2(32n)),
    +at_exact: {U32.to_nat(U32.add(pos, hs)) == Nat.add(U32.to_nat(pos), U32.to_nat(hs)) : Nat},
    stop_exact: {U32.to_nat(U32.add(U32.add(pos, hs), len)) == Nat.add(U32.to_nat(pos), Nat.add(U32.to_nat(hs), U32.to_nat(len))) : Nat},
    h: MNat.le(Nat.add(U32.to_nat(U32.add(pos, hs)), U32.to_nat(len)), U32.to_nat(end))) ->
    {after_cut(WS.bytes.cut(Cursor.cursor(n, t, pos, start, end), hs, len)) == WS.list.cut(View.cursor_view(Cursor.cursor(n, t, pos, start, end)), hs, len) : List<&2, U32> & List<&2, U32>}:
  +at = U32.add(pos, hs)
  +stop = U32.add(at, len)
  +leaf = Slice.slice_tree(at, len, n, t)
  +size = Slice.slice_count(at, len, n)
  +xs = List.take(&2, U32, View.byte_view(View.buf(n, t)), U32.to_nat(end))
  +ys = List.drop(&2, U32, xs, U32.to_nat(pos))
  +part = List.take(&2, U32, List.drop(&2, U32, ys, U32.to_nat(hs)), U32.to_nat(len))
  +count = Nat.add(U32.to_nat(hs), U32.to_nat(len))
  +r = List.drop(&2, U32, ys, count)
  +er = rest(xs, U32.to_nat(pos), count, U32.to_nat(stop), stop_exact)
  +ep = payload(n, t, pos, start, end, hs, len, lim, c, b, wide, at_exact, h)
  -orig = Bytes.slice(View.buf(n, t), at, len)
  -out : Bytes.Bytes & Bytes.Bytes = (View.buf(n, t), View.buf(size, leaf))
  %Equal.sym(Bytes.Bytes & Bytes.Bytes, orig, out, Hub.slice_bridge(n, t, at, len)) :
    {after_cut(WS.bytes.cut.rest(stop, start, end, _)) == (part, r) : List<&2, U32> & List<&2, U32>}
  %ep : {(View.byte_view(View.buf(size, leaf)), View.cursor_view(Cursor.cursor(n, t, stop, start, end))) == (_, r) : List<&2, U32> & List<&2, U32>}
  %er : {(View.byte_view(View.buf(size, leaf)), List.drop(&2, U32, xs, U32.to_nat(stop))) == (View.byte_view(View.buf(size, leaf)), _) : List<&2, U32> & List<&2, U32>}
  {==}
