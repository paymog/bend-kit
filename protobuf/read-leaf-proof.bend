import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ./protobuf.bend as P
import ./field-wire-proof.bend as Field
import ./state-view-proof.bend as S
import ./varint-encode-proof.bend as V
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W
import ./wire-cursor-proof.bend as Window
import ./wire-segment-proof.bend as Segment
import ./cursor-proof.bend as C
import ./fixed-wire-proof.bend as Fixed
import ./blob-wire-proof.bend as Blob
import ./read-tag-proof.bend as Tag

def Payload(+n: U32, +t: Tree.Tree<U32>, +i: U32, +kind: U32, -v: P.Value, +after: String) -> Type:
  &j: U32 -> {P.read_value(kind, C.cursor(Window.at(n, t, i))) == Done{(C.cursor(Window.at(n, t, j)), v)} : Result<&2, &1, P.Error, B.Cursor & P.Value>} &
    {U32.to_nat(j) == String.length(after) : Nat}

def lift(-A: Type, -r: Result<&2, &1, P.Error, A>, -x: A, -f: A -> Result<&2, &1, P.Error, B.Cursor & P.Value>,
    e: {r == Done{x} : Result<&2, &1, P.Error, A>}) ->
    {Result.bind(&2, &1, P.Error, A, B.Cursor & P.Value, r, f) == f(x) : Result<&2, &1, P.Error, B.Cursor & P.Value>}:
  %Equal.sym(Result<&2, &1, P.Error, A>, r, Done{x}, e) :
    {Result.bind(&2, &1, P.Error, A, B.Cursor & P.Value, _, f) == f(x) : Result<&2, &1, P.Error, B.Cursor & P.Value>}
  {==}

def word(+w: P.Word64, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +rest: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == pre ++ (Varint.wire(w) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Payload(n, t, i, 0, P.Varint{w}, pre ++ Varint.wire(w)):
  +wire = Varint.wire(w)
  +j = Packed.advance(String.length(wire), i)
  (j, (lift(B.Cursor & P.Word64, P.read_varint(C.cursor(Window.at(n, t, i))), (C.cursor(Window.at(n, t, j)), w), p => P.read_value.varint(p),
    Varint.read64(w, n, t, i, pre, rest, bound, room, wide, obs, pos)),
    Tag.next(n, t, i, wire, bound, room, wide, pre, rest, obs, pos)))

def fixed32(+v: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +rest: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == pre ++ (Lane.lanes(4n, v) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Payload(n, t, i, 5, P.Fixed32{v}, pre ++ Lane.lanes(4n, v)):
  +j = U32.add(i, 4)
  (j, (lift(B.Cursor & U32, P.read32(C.cursor(Window.at(n, t, i))), (C.cursor(Window.at(n, t, j)), v), p => P.read_value.fixed32(p),
    Fixed.read32(n, t, i, v, pre, rest, bound, room, wide, obs, pos)),
    Fixed.end4(i, n, v, pre, pos, Segment.inside_span(n, t, i, pre, Lane.lanes(4n, v), rest, obs, pos))))

def fixed64(+h: U32, +l: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +rest: String, +bound: Nat,
    room: N.lt(U32.to_nat(n), bound), wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == pre ++ ((Lane.lanes(4n, l) ++ Lane.lanes(4n, h)) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Payload(n, t, i, 1, P.Fixed64{P.Word64{h, l}}, pre ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))):
  +lo = Lane.lanes(4n, l)
  +hi = Lane.lanes(4n, h)
  +w : P.Word64 = P.Word64{h, l}
  +j = U32.add(i, 4)
  +k = U32.add(j, 4)
  +tail = hi ++ rest
  +pre1 = pre ++ lo
  +e : {W.observe(n, t) == pre ++ (lo ++ tail) : String} =
    %Packed.append_assoc(lo, hi, rest) : {W.observe(n, t) == pre ++ _ : String}
    obs
  +at1 = Fixed.end4(i, n, l, pre, pos, Segment.inside_span(n, t, i, pre, lo, tail, e, pos))
  +at2 = Fixed.end4(j, n, h, pre1, at1, Segment.inside_span(n, t, j, pre1, hi, rest, Tag.after_tag(n, t, pre, lo, tail, e), at1))
  (k, (lift(B.Cursor & P.Word64, P.read64(C.cursor(Window.at(n, t, i))), (C.cursor(Window.at(n, t, k)), w), p => P.read_value.fixed64(p),
    Fixed.read64(n, t, i, l, h, pre, rest, bound, room, wide, e, pos)),
    (%Packed.append_assoc(pre, lo, hi) : {U32.to_nat(k) == String.length(_) : Nat}; at2)))

def slot_end(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +pre: String, +rest: String,
    obs: {W.observe(n, t) == pre ++ (W.observe(m, part) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    {U32.to_nat(U32.add(i, m)) == String.length(pre ++ W.observe(m, part)) : Nat}:
  +len = W.observed_length(m, part)
  +p = W.observe(m, part)
  +within : N.le(Nat.add(U32.to_nat(m), U32.to_nat(i)), U32.to_nat(n)) =
    %len : N.le(Nat.add(_, U32.to_nat(i)), U32.to_nat(n))
    Segment.inside_span(n, t, i, pre, p, rest, obs, pos)
  %Equal.sym(Nat, String.length(pre ++ p), Nat.add(String.length(pre), String.length(p)), Packed.length_append(pre, p)) :
    {U32.to_nat(U32.add(i, m)) == _ : Nat}
  %pos : {U32.to_nat(U32.add(i, m)) == Nat.add(_, String.length(p)) : Nat}
  %Equal.sym(Nat, String.length(p), U32.to_nat(m), len) : {U32.to_nat(U32.add(i, m)) == Nat.add(U32.to_nat(i), _) : Nat}
  Fixed.add_inside(i, m, n, within)

def blob(+m: U32, +part: Tree.Tree<U32>, +n: U32, +t: Tree.Tree<U32>, +i: U32, +pre: String, +rest: String, +bound: Nat,
    clean: W.canon(n, t), part_clean: W.canon(m, part), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    valid: {U32.is_le(m, 2147483647) == True{} : Bool},
    +obs: {W.observe(n, t) == pre ++ ((Varint.wire(P.Word64{0, m}) ++ W.observe(m, part)) ++ rest) : String},
    +pos: {U32.to_nat(i) == String.length(pre) : Nat}) ->
    Payload(n, t, i, 2, P.Blob{V.bytes(m, part)}, pre ++ (Varint.wire(P.Word64{0, m}) ++ W.observe(m, part))):
  +hdr = Varint.wire(P.Word64{0, m})
  +p = W.observe(m, part)
  +j = Packed.advance(String.length(hdr), i)
  +k = U32.add(j, m)
  +short = N.lt_of_le_of_lt(U32.to_nat(n), Nat.add(U32.to_nat(n), 3n), bound, N.le_add_right(U32.to_nat(n), 3n), room)
  +e : {W.observe(n, t) == pre ++ (hdr ++ (p ++ rest)) : String} =
    %Packed.append_assoc(hdr, p, rest) : {W.observe(n, t) == pre ++ _ : String}
    obs
  +e1 = Tag.after_tag(n, t, pre, hdr, p ++ rest, e)
  +at1 = Tag.next(n, t, i, hdr, bound, short, wide, pre, p ++ rest, e, pos)
  +at2 = slot_end(n, t, j, m, part, pre ++ hdr, rest, e1, at1)
  (k, (lift(B.Cursor & B.Bytes, P.read_blob(C.cursor(Window.at(n, t, i))), (C.cursor(Window.at(n, t, k)), V.bytes(m, part)), v => P.read_value.blob(v),
    Blob.read(n, t, i, m, part, pre, rest, bound, clean, part_clean, room, wide, valid, e, pos)),
    (%Packed.append_assoc(pre, hdr, p) : {U32.to_nat(k) == String.length(_) : Nat}; at2)))

def Transition(+n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +stack: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +b: List<&2, S.FieldView>, +pre: String) -> Type:
  &j: U32 -> {U32.to_nat(j) == String.length(pre) : Nat} &
    {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(stack), S.reify(a)) ==
      Done{P.decode.state(C.cursor(Window.at(n, t, j)), d, S.frames(stack), S.reify(b))} : Result<&2, &1, P.Error, P.DecodeState>}

def step_value(+num: U32, +kind: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +d: Nat,
    +stack: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +out: List<&2, S.FieldView>,
    -v: P.Value, +prefix: String,
    head: {P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(stack), S.reify(a)) ==
      P.decode.step.kind(kind, C.cursor(Window.at(n, t, j)), d, S.frames(stack), S.reify(a), num) : Result<&2, &1, P.Error, P.DecodeState>},
    ordinary: {P.decode.step.kind(kind, C.cursor(Window.at(n, t, j)), d, S.frames(stack), S.reify(a), num) ==
      Result.bind(&2, &1, P.Error, B.Cursor & P.Value, P.DecodeState, P.read_value(kind, C.cursor(Window.at(n, t, j))),
        r => P.decode.step.value(d, S.frames(stack), S.reify(a), num, r)) : Result<&2, &1, P.Error, P.DecodeState>},
    pushed: {S.reify(out) == Con{P.Field{num, v}, S.reify(a)} : List<&1, P.Field>},
    payload: Payload(n, t, j, kind, v, prefix)) -> Transition(n, t, i, d, stack, a, out, prefix):
  (+k, (body, at)) = payload
  +c = Window.at(n, t, j)
  +end = Window.at(n, t, k)
  -x : Result<&2, &1, P.Error, P.DecodeState> = P.decode.step(C.cursor(Window.at(n, t, i)), d, S.frames(stack), S.reify(a))
  -y : Result<&2, &1, P.Error, P.DecodeState> = P.decode.step.kind(kind, C.cursor(c), d, S.frames(stack), S.reify(a), num)
  -outcome : Result<&2, &1, P.Error, P.DecodeState> = Done{P.decode.state(C.cursor(end), d, S.frames(stack), S.reify(out))}
  proof : {x == outcome : Result<&2, &1, P.Error, P.DecodeState>} =
    %Equal.sym(Result<&2, &1, P.Error, P.DecodeState>, x, y, head) : {_ == outcome : Result<&2, &1, P.Error, P.DecodeState>}
    %Equal.sym(Result<&2, &1, P.Error, P.DecodeState>, y, Result.bind(&2, &1, P.Error, B.Cursor & P.Value, P.DecodeState,
      P.read_value(kind, C.cursor(c)), r => P.decode.step.value(d, S.frames(stack), S.reify(a), num, r)), ordinary) :
      {_ == outcome : Result<&2, &1, P.Error, P.DecodeState>}
    %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Value>, P.read_value(kind, C.cursor(c)), Done{(C.cursor(end), v)}, body) :
      {Result.bind(&2, &1, P.Error, B.Cursor & P.Value, P.DecodeState, _, r => P.decode.step.value(d, S.frames(stack), S.reify(a), num, r)) ==
        outcome : Result<&2, &1, P.Error, P.DecodeState>}
    %Equal.sym(List<&1, P.Field>, S.reify(out), Con{P.Field{num, v}, S.reify(a)}, pushed) :
      {Done{P.decode.state(C.cursor(end), d, S.frames(stack), Con{P.Field{num, v}, S.reify(a)})} ==
        Done{P.decode.state(C.cursor(end), d, S.frames(stack), _)} : Result<&2, &1, P.Error, P.DecodeState>}
    {==}
  (k, (at, proof))

def tagged(+num: U32, +kind: U32, +n: U32, +t: Tree.Tree<U32>, +i: U32, +d: Nat, +stack: List<&2, S.FrameView>,
    +a: List<&2, S.FieldView>, +out: List<&2, S.FieldView>, -v: P.Value, +pre: String, +payload: String, +rest: String, +bound: Nat,
    +room: N.lt(U32.to_nat(n), bound), +wide: N.le(bound, L.pow2(32n)), vn: Field.valid(num), vk: {U32.and(kind, 7) == kind : U32},
    +obs: {W.observe(n, t) == pre ++ ((Field.tag(num, kind) ++ payload) ++ rest) : String}, +pos: {U32.to_nat(i) == String.length(pre) : Nat},
    pushed: {S.reify(out) == Con{P.Field{num, v}, S.reify(a)} : List<&1, P.Field>},
    ordinary: @+c: C.PbWindow -> {P.decode.step.kind(kind, C.cursor(c), d, S.frames(stack), S.reify(a), num) ==
      Result.bind(&2, &1, P.Error, B.Cursor & P.Value, P.DecodeState, P.read_value(kind, C.cursor(c)),
        r => P.decode.step.value(d, S.frames(stack), S.reify(a), num, r)) : Result<&2, &1, P.Error, P.DecodeState>},
    read: @+j: U32 -> {W.observe(n, t) == (pre ++ Field.tag(num, kind)) ++ (payload ++ rest) : String} ->
      {U32.to_nat(j) == String.length(pre ++ Field.tag(num, kind)) : Nat} ->
      Payload(n, t, j, kind, v, (pre ++ Field.tag(num, kind)) ++ payload)) ->
    Transition(n, t, i, d, stack, a, out, pre ++ (Field.tag(num, kind) ++ payload)):
  +tag = Field.tag(num, kind)
  +tail = payload ++ rest
  +j = Packed.advance(String.length(tag), i)
  +e : {W.observe(n, t) == pre ++ (tag ++ tail) : String} =
    %Packed.append_assoc(tag, payload, rest) : {W.observe(n, t) == pre ++ _ : String}
    obs
  %Packed.append_assoc(pre, tag, payload) : Transition(n, t, i, d, stack, a, out, _)
  step_value(num, kind, n, t, i, j, d, stack, a, out, v, (pre ++ tag) ++ payload,
    Tag.exact(num, kind, n, t, i, d, stack, a, pre, tail, bound, room, wide, vn, vk, e, pos),
    ordinary(Window.at(n, t, j)), pushed,
    read(j, Tag.after_tag(n, t, pre, tag, tail, e), Tag.next(n, t, i, tag, bound, room, wide, pre, tail, e, pos)))
