import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ../bytes/bytes.bend as Local
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/PROOF.bend as BytesProof
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-model.bend as Buffer
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/reverse-proof.bend as Reverse
import ../bytes/slice-proof.bend as Slice
import ../bytes/ops-proof.bend as Ops
import ./protobuf.bend as P
import ./varint-encode-proof.bend as V
import ./varint-wire-write-proof.bend as W
import ./varint-wire-capacity-proof.bend as Cap
import ./wire-cursor-proof.bend as Window
import ./cursor-proof.bend as C
import ./field-write-proof.bend as Field
import ./blob-read-proof.bend as Read
import ./wire-segment-proof.bend as Segment
import ./varint-roundtrip-proof.bend as Varint

def write_exact(+n: U32, +t: Tree.Tree<U32>, +m: U32, +part: Tree.Tree<U32>, +cap: U32,
    fit: N.le(Nat.add(U32.to_nat(n), U32.to_nat(m)), Cap.cap_at(cap))) ->
    {P.append(V.bytes(n, t), V.bytes(m, part), cap) == V.view(Field.append(True{}, n, t, m, part)) : Result<&2, &1, P.Error, B.Bytes>}:
  +c = U32.min(cap, 2147483647)
  +ok = Bool.and(U32.is_le(n, c), U32.is_le(m, U32.sub(c, n)))
  %Equal.sym(Bool, ok, True{}, Cap.write_fits(n, m, cap, fit)) :
    {P.append.limit(_, V.bytes(n, t), V.bytes(m, part)) == V.view(Field.append(True{}, n, t, m, part)) : Result<&2, &1, P.Error, B.Bytes>}
  Field.append_exact(True{}, n, t, m, part)

def append(+n: U32, +t: Tree.Tree<U32>, +m: U32, +part: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    h: W.canon(n, t), clean: W.canon(m, part), fit: N.le(Nat.add(U32.to_nat(n), U32.to_nat(m)), Cap.cap_at(cap)),
    room: N.lt(Nat.add(Nat.add(U32.to_nat(n), U32.to_nat(m)), 3n), bound), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.append(V.bytes(n, t), V.bytes(m, part), cap), W.observe(n, t) ++ W.observe(m, part)):
  +end = U32.add(n, m)
  +out = Packed.append(n, t, m, part)
  +text = W.observe(n, t) ++ W.observe(m, part)
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.append(V.bytes(n, t), V.bytes(m, part), cap), V.view(V.Wrote{end, out}), write_exact(n, t, m, part, cap, fit)) :
    Cap.Encoded(_, text)
  Cap.observed(V.Wrote{end, out}, text,
    (end, (out, ({==}, Buffer.append_tree(n, t, m, part, h, clean, bound, room, wide)))))

def text_slice(+before: String, +mid: String, +after: String) ->
    {String.take(String.drop(before ++ (mid ++ after), String.length(before)), String.length(mid)) == mid : String}:
  %Equal.sym(String, String.take(String.drop(before ++ (mid ++ after), String.length(before)), String.length(mid)), Model.take_s(String.length(mid), Lane.drop_s(String.length(before), before ++ (mid ++ after))), Slice.window_bridge(before ++ (mid ++ after), String.length(before), String.length(mid))) : {_ == mid : String}
  %Equal.sym(String, Lane.drop_s(String.length(before), before ++ (mid ++ after)), mid ++ after, Model.drop_append_len(before, mid ++ after)) : {Model.take_s(String.length(mid), _) == mid : String}
  Model.take_append_len(mid, after)

def slice_text(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +before: String, +after: String, +bound: Nat,
    h: W.canon(n, t), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), wide: N.le(bound, L.pow2(32n)),
    obs: {W.observe(n, t) == before ++ (W.observe(m, part) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {W.observe(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t)) == W.observe(m, part) : String}:
  +mid = W.observe(m, part)
  +s = before ++ (mid ++ after)
  +k = U32.to_nat(i)
  +l = U32.to_nat(m)
  +b = Slice.slice_count(i, m, n)
  +a = Slice.slice_tree(i, m, n, t)
  Equal.trans(String, W.observe(b, a), String.take(String.drop(W.observe(n, t), k), l), mid,
    Slice.slice_str.tree(n, t, i, m, h, bound, room, wide),
    (%Equal.sym(String, W.observe(n, t), s, obs) : {String.take(String.drop(_, k), l) == mid : String};
     %Equal.sym(Nat, k, String.length(before), start) : {String.take(String.drop(s, _), l) == mid : String};
     %W.observed_length(m, part) : {String.take(String.drop(s, String.length(before)), _) == mid : String};
     text_slice(before, mid, after)))

def payload_fits(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +before: String, +after: String,
    obs: {W.observe(n, t) == before ++ (W.observe(m, part) ++ after) : String}, start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    N.le(Nat.add(U32.to_nat(i), U32.to_nat(m)), U32.to_nat(n)):
  +s = before ++ (W.observe(m, part) ++ after)
  %Equal.sym(Nat, Nat.add(U32.to_nat(i), U32.to_nat(m)), Nat.add(U32.to_nat(m), U32.to_nat(i)), N.add_comm(U32.to_nat(i), U32.to_nat(m))) : N.le(_, U32.to_nat(n))
  %Equal.sym(Nat, U32.to_nat(i), String.length(before), start) : N.le(Nat.add(U32.to_nat(m), _), U32.to_nat(n))
  %W.observed_length(m, part) : N.le(Nat.add(_, String.length(before)), U32.to_nat(n))
  %Segment.size_observation(n, t, s, obs) : N.le(Nat.add(String.length(W.observe(m, part)), String.length(before)), _)
  Segment.span_length(before, W.observe(m, part), after)

def ext_tree(+len: U32, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +bound: Nat,
    +ha: W.canon(len, a), +hb: W.canon(len, b), +room: N.lt(Nat.add(U32.to_nat(len), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    e: {W.observe(len, a) == W.observe(len, b) : String}) -> {a == b : Tree.Tree<U32>}:
  +d = Local.depth(Local.words(len))
  +n = U32.to_nat(len)
  +xa = Model.bytes_of(a)
  +xb = Model.bytes_of(b)
  +sa = Model.take_s(n, xa)
  +sb = Model.take_s(n, xb)
  +ha1 = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, a), len), ha)
  +hb1 = Model.and_right(U32.is_le(len, 4294967292), Local.canonical.go(d, Tree.reify(U32, b), len), hb)
  +hd = Reverse.depth_of(len, bound, room, wide)
  +same : {sb == sa : String} =
    %Ops.str_tree(len, a, Reverse.shape_of_canon(d, a, len, ha1), bound, room, wide) : {sb == _ : String}
    %Ops.str_tree(len, b, Reverse.shape_of_canon(d, b, len, hb1), bound, room, wide) : {_ == W.observe(len, a) : String}
    Equal.sym(String, W.observe(len, a), W.observe(len, b), e)
  +drop_a = Reverse.len_drop(d, a, n, Reverse.shape_of_canon(d, a, len, ha1))
  +drop_b = Reverse.len_drop(d, b, n, Reverse.shape_of_canon(d, b, len, hb1))
  +dl = Nat.sub(Nat.mul(L.pow2(d), 4n), n)
  +sizes = Equal.trans(Nat, String.length(Lane.drop_s(n, xa)), dl, String.length(Lane.drop_s(n, xb)),
    drop_a, Equal.sym(Nat, String.length(Lane.drop_s(n, xb)), dl, drop_b))
  za = Model.canon_zero(d, a, len, U32.is_lt(len, Model.half_u(d)), {==}, Model.triple(d, a, Reverse.shape_of_canon(d, a, len, ha1)), hd, ha1)
  zb = Model.canon_zero(d, b, len, U32.is_lt(len, Model.half_u(d)), {==}, Model.triple(d, b, Reverse.shape_of_canon(d, b, len, hb1)), hd, hb1)
  Model.ext(d, a, b, Model.triple(d, a, Reverse.shape_of_canon(d, a, len, ha1)), Model.triple(d, b, Reverse.shape_of_canon(d, b, len, hb1)),
    Reverse.same_bytes(n, xa, xb, sa, {==}, same, za, zb, sizes))

def same_bytes(+b: U32, +a: Tree.Tree<U32>, +m: U32, +part: Tree.Tree<U32>, +bound: Nat,
    +ca: W.canon(b, a), +cb: W.canon(m, part), +room: N.lt(Nat.add(U32.to_nat(m), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +text: {W.observe(b, a) == W.observe(m, part) : String}) -> {V.bytes(b, a) == V.bytes(m, part) : B.Bytes}:
  +u = U32.to_nat(m)
  +len = Equal.trans(Nat, U32.to_nat(b), String.length(W.observe(b, a)), u,
    Equal.sym(Nat, String.length(W.observe(b, a)), U32.to_nat(b), W.observed_length(b, a)),
    Equal.trans(Nat, String.length(W.observe(b, a)), String.length(W.observe(m, part)), u,
      Equal.cong(String, Nat, x => String.length(x), W.observe(b, a), W.observe(m, part), text), W.observed_length(m, part)))
  +el = L.u32_to_nat_inj(b, m, len)
  %el : {V.bytes(b, a) == V.bytes(_, part) : B.Bytes}
  +other : W.canon(b, part) = (%Equal.sym(U32, b, m, el) : W.canon(_, part); cb)
  +br : N.lt(Nat.add(U32.to_nat(b), 3n), bound) = (%Equal.sym(Nat, U32.to_nat(b), u, len) : N.lt(Nat.add(_, 3n), bound); room)
  +same : {W.observe(b, a) == W.observe(b, part) : String} =
    %Equal.sym(U32, b, m, el) : {W.observe(b, a) == W.observe(_, part) : String}
    text
  Equal.cong(Tree.Tree<U32>, B.Bytes, x => V.bytes(b, x), a, part, ext_tree(b, a, part, bound, ca, other, br, wide, same))

def blob_equal(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +bound: Nat,
    +clean: W.canon(m, part), +full_clean: W.canon(n, t), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    fit: N.le(Nat.add(U32.to_nat(i), U32.to_nat(m)), U32.to_nat(n)),
    +text: {W.observe(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t)) == W.observe(m, part) : String}) ->
    {V.bytes(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t)) == V.bytes(m, part) : B.Bytes}:
  +u = U32.to_nat(m)
  +small = N.le_trans(u, Nat.add(U32.to_nat(i), u), U32.to_nat(n), N.le_add_left(u, U32.to_nat(i)), fit)
  +mr = N.lt_of_le_of_lt(Nat.add(u, 3n), Nat.add(U32.to_nat(n), 3n), bound, N.add_le_add_right(u, U32.to_nat(n), 3n, small), room)
  same_bytes(Slice.slice_count(i, m, n), Slice.slice_tree(i, m, n, t), m, part, bound,
    Slice.slice_canonical.tree(n, t, i, m, full_clean, bound, room, wide), clean, mr, wide, text)

def payload(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +before: String, +after: String, +bound: Nat,
    +h: W.canon(n, t), clean: W.canon(m, part), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    +obs: {W.observe(n, t) == before ++ (W.observe(m, part) ++ after) : String}, +start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read_blob.fits(True{}, C.cursor(Window.at(n, t, i)), m) ==
      Done{(C.cursor(Window.at(n, t, U32.add(i, m))), V.bytes(m, part))} : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  +b = Slice.slice_count(i, m, n)
  +a = Slice.slice_tree(i, m, n, t)
  +e = blob_equal(n, t, i, m, part, bound, clean, h, room, wide,
    payload_fits(n, t, i, m, part, before, after, obs, start), slice_text(n, t, i, m, part, before, after, bound, h, room, wide, obs, start))
  Equal.trans(Result<&2, &1, P.Error, B.Cursor & B.Bytes>, P.read_blob.fits(True{}, C.cursor(Window.at(n, t, i)), m),
    Done{(C.cursor(Window.at(n, t, U32.add(i, m))), V.bytes(b, a))},
    Done{(C.cursor(Window.at(n, t, U32.add(i, m))), V.bytes(m, part))}, Read.exact_fits(True{}, n, t, i, 0, n, m),
    Equal.cong(B.Bytes, Result<&2, &1, P.Error, B.Cursor & B.Bytes>, p => Done{(C.cursor(Window.at(n, t, U32.add(i, m))), p)}, V.bytes(b, a), V.bytes(m, part), e))

def full_read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +m: U32, +part: Tree.Tree<U32>,
    valid: {U32.is_le(m, 2147483647) == True{} : Bool},
    header: {P.read_varint32(C.cursor(Window.at(n, t, i))) ==
      Done{(C.cursor(Window.at(n, t, j)), P.Word64{0, m})} : Result<&2, &1, P.Error, B.Cursor & P.Word64>},
    fits: {B.fits(n, j, m) == True{} : Bool},
    body: {P.read_blob.fits(True{}, C.cursor(Window.at(n, t, j)), m) ==
      Done{(C.cursor(Window.at(n, t, U32.add(j, m))), V.bytes(m, part))} : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}) ->
    {P.read_blob(C.cursor(Window.at(n, t, i))) ==
      Done{(C.cursor(Window.at(n, t, U32.add(j, m))), V.bytes(m, part))} : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  +c = Window.at(n, t, i)
  +h = Window.at(n, t, j)
  -out : Result<&2, &1, P.Error, B.Cursor & B.Bytes> = Done{(C.cursor(Window.at(n, t, U32.add(j, m))), V.bytes(m, part))}
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(C.cursor(c)), Done{(C.cursor(h), P.Word64{0, m})}, header) :
    {Result.bind(&2, &1, P.Error, B.Cursor & P.Word64, B.Cursor & B.Bytes, _, r => P.read_blob.word(r)) == out : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}
  %Equal.sym(Bool, U32.is_le(m, 2147483647), True{}, valid) : {P.read_blob.length(_, C.cursor(h), m) == out : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}
  %Equal.sym(Bool, B.fits(n, j, m), True{}, fits) : {P.read_blob.fits(_, C.cursor(h), m) == out : Result<&2, &1, P.Error, B.Cursor & B.Bytes>}
  body

def read(+n: U32, +t: Tree.Tree<U32>, +i: U32, +m: U32, +part: Tree.Tree<U32>, +before: String, +after: String, +bound: Nat,
    h: W.canon(n, t), clean: W.canon(m, part), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    valid: {U32.is_le(m, 2147483647) == True{} : Bool},
    +obs: {W.observe(n, t) == before ++ (Varint.wire(P.Word64{0, m}) ++ (W.observe(m, part) ++ after)) : String},
    +start: {U32.to_nat(i) == String.length(before) : Nat}) ->
    {P.read_blob(C.cursor(Window.at(n, t, i))) ==
      Done{(C.cursor(Window.at(n, t, U32.add(Packed.advance(String.length(Varint.wire(P.Word64{0, m})), i), m))), V.bytes(m, part))} :
        Result<&2, &1, P.Error, B.Cursor & B.Bytes>}:
  +hdr = Varint.wire(P.Word64{0, m})
  +pre = before ++ hdr
  +tail = W.observe(m, part) ++ after
  +j = Packed.advance(String.length(hdr), i)
  +u = U32.to_nat(n)
  +short = N.lt_of_le_of_lt(u, Nat.add(u, 3n), bound, N.le_add_right(u, 3n), room)
  +begin_payload = Segment.end_index(n, i, before, hdr, bound, short, wide,
    Segment.inside_span(n, t, i, before, hdr, tail, obs, start), start)
  +whole : {W.observe(n, t) == pre ++ tail : String} =
    %Equal.sym(String, pre ++ tail, before ++ (hdr ++ tail), Packed.append_assoc(before, hdr, tail)) : {W.observe(n, t) == _ : String}
    obs
  +fit : {B.fits(n, j, m) == True{} : Bool} =
    %Equal.sym(Bool, B.fits(n, j, m), Nat.is_le(Nat.add(U32.to_nat(j), U32.to_nat(m)), u), L.u32_fits_nat(n, j, m)) : {_ == True{} : Bool}
    payload_fits(n, t, j, m, part, pre, after, whole, begin_payload)
  full_read(n, t, i, j, m, part, valid, Varint.read32(m, n, t, i, before, tail, bound, short, wide, obs, start), fit,
    payload(n, t, j, m, part, pre, after, bound, h, clean, room, wide, whole, begin_payload))

def write_tail(+i: U32, +t: Tree.Tree<U32>, +n: U32, +a: Tree.Tree<U32>, +m: U32, +part: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    +fit: N.le(Nat.add(Cap.size(i, Varint.wire(P.Word64{0, m})), U32.to_nat(m)), Cap.cap_at(cap)),
    margin: N.lt(Nat.add(Nat.add(Cap.size(i, Varint.wire(P.Word64{0, m})), U32.to_nat(m)), 3n), bound),
    +obs: {W.observe(n, a) == W.observe(i, t) ++ Varint.wire(P.Word64{0, m}) : String},
    clean: W.canon(n, a), part_clean: W.canon(m, part), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.append(V.bytes(n, a), V.bytes(m, part), cap), (W.observe(i, t) ++ Varint.wire(P.Word64{0, m})) ++ W.observe(m, part)):
  +hdr = Varint.wire(P.Word64{0, m})
  +left = W.observe(i, t) ++ hdr
  +e = Equal.trans(Nat, U32.to_nat(n), String.length(left), Cap.size(i, hdr),
    Equal.sym(Nat, String.length(left), U32.to_nat(n), Segment.size_observation(n, a, left, obs)),
    Equal.trans(Nat, String.length(left), Nat.add(String.length(W.observe(i, t)), String.length(hdr)), Cap.size(i, hdr),
      Packed.length_append(W.observe(i, t), hdr),
      Equal.cong(Nat, Nat, x => Nat.add(x, String.length(hdr)), String.length(W.observe(i, t)), U32.to_nat(i), W.observed_length(i, t))))
  %obs : Cap.Encoded(P.append(V.bytes(n, a), V.bytes(m, part), cap), _ ++ W.observe(m, part))
  append(n, a, m, part, cap, bound, clean, part_clean,
    (%Equal.sym(Nat, U32.to_nat(n), Cap.size(i, hdr), e) : N.le(Nat.add(_, U32.to_nat(m)), Cap.cap_at(cap)); fit),
    (%Equal.sym(Nat, U32.to_nat(n), Cap.size(i, hdr), e) : N.lt(Nat.add(Nat.add(_, U32.to_nat(m)), 3n), bound); margin), wide)

def write(+i: U32, +t: Tree.Tree<U32>, +m: U32, +part: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    +fit: N.le(Nat.add(Cap.size(i, Varint.wire(P.Word64{0, m})), U32.to_nat(m)), Cap.cap_at(cap)),
    +margin: N.lt(Nat.add(Nat.add(Cap.size(i, Varint.wire(P.Word64{0, m})), U32.to_nat(m)), 3n), bound),
    clean: W.canon(i, t), part_clean: W.canon(m, part), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_value(P.Blob{V.bytes(m, part)}, V.bytes(i, t), cap),
      W.observe(i, t) ++ (Varint.wire(P.Word64{0, m}) ++ W.observe(m, part))):
  +w : P.Word64 = P.Word64{0, m}
  +hdr = Varint.wire(w)
  +x = W.observe(i, t)
  +y = W.observe(m, part)
  +n = Cap.size(i, hdr)
  +sum = Nat.add(n, U32.to_nat(m))
  +le = N.le_add_right(n, U32.to_nat(m))
  %Packed.append_assoc(x, hdr, y) : Cap.Encoded(P.write_value(P.Blob{V.bytes(m, part)}, V.bytes(i, t), cap), _)
  Cap.chain(P.write_varint(w, V.bytes(i, t), cap), x ++ hdr, y, b => P.append(b, V.bytes(m, part), cap),
    Cap.encode(w, i, t, cap, bound, clean, N.le_trans(n, sum, Cap.cap_at(cap), le, fit),
      N.lt_of_le_of_lt(Nat.add(n, 3n), Nat.add(sum, 3n), bound, N.add_le_add_right(n, sum, 3n, le), margin), wide),
    +end => +a => obs => canon => write_tail(i, t, end, a, m, part, cap, bound, fit, margin, obs, canon, part_clean, wide))
