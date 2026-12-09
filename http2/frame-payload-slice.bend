import Base
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ./frame-window-proof.bend as Window
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def text(+len: U32, +n: U32, +src: Tree.Tree<U32>, +out: Tree.Tree<U32>, +lim: Nat,
    cs: Wire.Canon(len, src), +co: Wire.Canon(n, out), bs: Wire.Bounded(len, lim), +bo: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n)), inside: MNat.le(9n+U32.to_nat(len), U32.to_nat(n)),
    read: {Model.take_s(U32.to_nat(len), Lane.drop_s(9n, Model.bytes_of(out))) == Model.take_s(U32.to_nat(len), Model.bytes_of(src)) : String}) ->
    {Bytes.to_string(Window.part(n, out, 9, len)) == Wire.text(len, src) : String}:
  +k = U32.to_nat(len)
  +s = Model.bytes_of(out)
  +target = Model.take_s(k, Model.bytes_of(src))
  %Equal.sym(String, Bytes.to_string(Window.part(n, out, 9, len)), Model.take_s(k, Lane.drop_s(9n, Wire.text(n, out))),
      Window.window(n, out, 9, len, lim, co, bo, fits)) : {_ == Wire.text(len, src) : String}
  %Equal.sym(String, Wire.text(n, out), Model.take_s(U32.to_nat(n), s), Wire.visible(n, out, lim, co, bo, fits)) :
    {Model.take_s(k, Lane.drop_s(9n, _)) == Wire.text(len, src) : String}
  %Equal.sym(String, Model.take_s(k, Lane.drop_s(9n, Model.take_s(U32.to_nat(n), s))), Model.take_s(k, Lane.drop_s(9n, s)),
      Slice.window_prefix(9n, k, U32.to_nat(n), s, inside)) : {_ == Wire.text(len, src) : String}
  %Equal.sym(String, Wire.text(len, src), target, Wire.visible(len, src, lim, cs, bs, fits)) :
    {Model.take_s(k, Lane.drop_s(9n, s)) == _ : String}
  read

def equal(+len: U32, +n: U32, +src: Tree.Tree<U32>, +out: Tree.Tree<U32>, +lim: Nat,
    cs: Wire.Canon(len, src), co: Wire.Canon(n, out), bs: Wire.Bounded(len, lim), +bo: Wire.Bounded(n, lim),
    +fits: MNat.le(lim, Lemmas.pow2(32n)), same: {Bytes.to_string(Window.part(n, out, 9, len)) == Wire.text(len, src) : String}) ->
    {Window.part(n, out, 9, len) == Head.buf(len, src) : Bytes.Bytes}:
  +count = Slice.slice_count(9, len, n)
  Window.same_bytes(count, Slice.slice_tree(9, len, n, out), len, src, lim,
    Slice.slice_canonical.tree(n, out, 9, len, co, lim, bo, fits), cs,
    Window.shrink(count, n, lim, Window.slice_le(n, 9, len), bo), bs, fits, same)
