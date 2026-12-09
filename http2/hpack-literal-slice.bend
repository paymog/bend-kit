import Base
import ./hpack.bend as Hp
import ./hpack-cursor-proof.bend as Cursor
import ./frame-bytes-proof.bend as Wire
import ./frame-header-proof.bend as Head
import ./frame-window-proof.bend as Window
import ../bytes/canonical-model.bend as Model
import ../bytes/hub-proof.bend as Hub
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def text(+before: String, +body: String, +after: String) ->
    {Model.take_s(String.length(body), Lane.drop_s(String.length(before), before ++ (body ++ after))) == body : String}:
  %Equal.sym(String, Lane.drop_s(String.length(before), before ++ (body ++ after)), body ++ after, Model.drop_append_len(before, body ++ after)) :
    {Model.take_s(String.length(body), _) == body : String}
  Model.take_append_len(body, after)

def observed(+len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +body: String, +before: String, +after: String,
    span: {Wire.text(len, t) == before ++ (body ++ after) : String},
    start: {U32.to_nat(i) == String.length(before) : Nat}, width: {U32.to_nat(count) == String.length(body) : Nat},
    view: {Bytes.to_string(Window.part(len, t, i, count)) == Model.take_s(U32.to_nat(count), Lane.drop_s(U32.to_nat(i), Wire.text(len, t))) : String}) ->
    {Bytes.to_string(Window.part(len, t, i, count)) == body : String}:
  %Equal.sym(String, Bytes.to_string(Window.part(len, t, i, count)), Model.take_s(U32.to_nat(count), Lane.drop_s(U32.to_nat(i), Wire.text(len, t))), view) : {_ == body : String}
  %Equal.sym(String, Wire.text(len, t), before ++ (body ++ after), span) : {Model.take_s(U32.to_nat(count), Lane.drop_s(U32.to_nat(i), _)) == body : String}
  %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : {Model.take_s(U32.to_nat(count), Lane.drop_s(_, before ++ (body ++ after))) == body : String}
  %Equal.sym(Nat, U32.to_nat(count), String.length(body), width) : {Model.take_s(_, Lane.drop_s(String.length(before), before ++ (body ++ after))) == body : String}
  text(before, body, after)

def equal(+len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +payload: Tree.Tree<U32>, +limit: Nat,
    block: Wire.Canon(len, t), canon: Wire.Canon(count, payload), +bound: Wire.Bounded(len, limit), +width: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len)),
    view: {Bytes.to_string(Window.part(len, t, i, count)) == Wire.text(count, payload) : String}) ->
    {Window.part(len, t, i, count) == Head.buf(count, payload) : Bytes.Bytes}:
  +n = Slice.slice_count(i, count, len)
  +s = Slice.slice_tree(i, count, len, t)
  +r : MNat.le(U32.to_nat(count), U32.to_nat(len)) = MNat.le_trans(U32.to_nat(count), Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len), MNat.le_add_left(U32.to_nat(count), U32.to_nat(i)), room)
  Window.same_bytes(n, s, count, payload, limit,
    Slice.slice_canonical.tree(len, t, i, count, block, limit, bound, width), canon,
    Window.shrink(n, len, limit, Window.slice_le(len, i, count), bound), Window.shrink(count, len, limit, r, bound), width, view)

def slice(+len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +payload: Tree.Tree<U32>,
    actual: {Bytes.slice(Head.buf(len, t), i, count) == (Head.buf(len, t), Window.part(len, t, i, count)) : Bytes.Bytes & Bytes.Bytes},
    eq: {Window.part(len, t, i, count) == Head.buf(count, payload) : Bytes.Bytes}) ->
    {Bytes.slice(Head.buf(len, t), i, count) == (Head.buf(len, t), Head.buf(count, payload)) : Bytes.Bytes & Bytes.Bytes}:
  %eq : {Bytes.slice(Head.buf(len, t), i, count) == (Head.buf(len, t), _) : Bytes.Bytes & Bytes.Bytes}
  actual

def body(+huff: Bool, +len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +payload: Tree.Tree<U32>, +text: String,
    room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len)),
    eq: {Window.part(len, t, i, count) == Head.buf(count, payload) : Bytes.Bytes},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, payload)) == Some{text} : Maybe<&2, String>}) ->
    {Hp.literal.bytes(huff, Hp.Cursor{Head.buf(len, t), i, len}, count) ==
      Some{(Hp.Cursor{Head.buf(len, t), U32.add(i, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}:
  Cursor.literal(huff, Head.buf(len, t), Head.buf(count, payload), text, i, count, len,
    Head.fits(len, i, count, room), slice(len, i, count, t, payload, Hub.slice_bridge(len, t, i, count), eq), decoded)

def recover(+len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +payload: Tree.Tree<U32>, +limit: Nat,
    +before: String, +after: String, +block: Wire.Canon(len, t), canon: Wire.Canon(count, payload),
    +bound: Wire.Bounded(len, limit), +fits: MNat.le(limit, Lemmas.pow2(32n)),
    room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len)),
    span: {Wire.text(len, t) == before ++ (Wire.text(count, payload) ++ after) : String},
    start: {U32.to_nat(i) == String.length(before) : Nat}, width: {U32.to_nat(count) == String.length(Wire.text(count, payload)) : Nat}) ->
    {Window.part(len, t, i, count) == Head.buf(count, payload) : Bytes.Bytes}:
  equal(len, i, count, t, payload, limit, block, canon, bound, fits, room,
    observed(len, i, count, t, Wire.text(count, payload), before, after, span, start, width, Window.window(len, t, i, count, limit, block, bound, fits)))

def round(+huff: Bool, +len: U32, +i: U32, +count: U32, +t: Tree.Tree<U32>, +payload: Tree.Tree<U32>, +limit: Nat,
    +text: String, +before: String, +after: String, block: Wire.Canon(len, t), canon: Wire.Canon(count, payload),
    bound: Wire.Bounded(len, limit), fits: MNat.le(limit, Lemmas.pow2(32n)),
    +room: MNat.le(Nat.add(U32.to_nat(i), U32.to_nat(count)), U32.to_nat(len)),
    span: {Wire.text(len, t) == before ++ (Wire.text(count, payload) ++ after) : String},
    start: {U32.to_nat(i) == String.length(before) : Nat}, width: {U32.to_nat(count) == String.length(Wire.text(count, payload)) : Nat},
    decoded: {Hp.literal.decoded(huff, Head.buf(count, payload)) == Some{text} : Maybe<&2, String>}) ->
    {Hp.literal.bytes(huff, Hp.Cursor{Head.buf(len, t), i, len}, count) ==
      Some{(Hp.Cursor{Head.buf(len, t), U32.add(i, count), len}, text)} : Maybe<&1, Hp.Cursor & String>}:
  body(huff, len, i, count, t, payload, text, room,
    recover(len, i, count, t, payload, limit, before, after, block, canon, bound, fits, room, span, start, width), decoded)
