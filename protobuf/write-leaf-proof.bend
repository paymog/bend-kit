import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/append-proof.bend as Packed
import ./protobuf.bend as P
import ./field-wire-proof.bend as Field
import ./fixed-wire-proof.bend as FixedRead
import ./fixed-write-wire-proof.bend as Fixed
import ./blob-wire-proof.bend as Blob
import ./varint-roundtrip-proof.bend as Varint
import ./varint-encode-proof.bend as V
import ./varint-wire-write-proof.bend as W
import ./varint-wire-capacity-proof.bend as Cap

def Fit(+i: U32, +s: String, cap: U32) -> Data:
  N.le(Cap.size(i, s), Cap.cap_at(cap))

def Room(+i: U32, +s: String, bound: Nat) -> Data:
  N.lt(Nat.add(Cap.size(i, s), 3n), bound)

def tagged(+n: U32, +k: U32, +i: U32, +t: Tree.Tree<U32>, +s: String, +cap: U32, +bound: Nat,
    -next: B.Bytes -> Result<&2, &1, P.Error, B.Bytes>, vn: Field.valid(n), clean: W.canon(i, t),
    +fit: Fit(i, Field.tag(n, k) ++ s, cap), +room: Room(i, Field.tag(n, k) ++ s, bound), +wide: N.le(bound, L.pow2(32n)),
    writer: @+j: U32 -> @+a: Tree.Tree<U32> -> W.canon(j, a) -> Fit(j, s, cap) -> Room(j, s, bound) ->
      Cap.Encoded(next(V.bytes(j, a)), W.observe(j, a) ++ s)) ->
    Cap.Encoded(Result.bind(&2, &1, P.Error, B.Bytes, B.Bytes, P.write_tag(n, k, V.bytes(i, t), cap), next),
      W.observe(i, t) ++ (Field.tag(n, k) ++ s)):
  +tag = Field.tag(n, k)
  Cap.join_write(i, t, tag, s, cap, bound, P.write_tag(n, k, V.bytes(i, t), cap), next, fit, room,
    Field.write_tag(n, k, i, t, cap, bound, vn, clean, Cap.left_fit(i, tag, s, cap, fit), Cap.left_room(i, tag, s, bound, room), wide), writer)

def varint(+n: U32, +w: P.Word64, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    vn: Field.valid(n), clean: W.canon(i, t), fit: Fit(i, Field.tag(n, 0) ++ Varint.wire(w), cap),
    room: Room(i, Field.tag(n, 0) ++ Varint.wire(w), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_field(n, P.Varint{w}, V.bytes(i, t), cap), W.observe(i, t) ++ (Field.tag(n, 0) ++ Varint.wire(w))):
  tagged(n, 0, i, t, Varint.wire(w), cap, bound, b => P.write_value(P.Varint{w}, b, cap), vn, clean, fit, room, wide,
    +j => +a => canon => fits => margin => Cap.encode(w, j, a, cap, bound, canon, fits, margin, wide))

def fixed32_body(+w: U32, +j: U32, +a: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    canon: W.canon(j, a), fits: Fit(j, Lane.lanes(4n, w), cap), margin: Room(j, Lane.lanes(4n, w), bound), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_fixed32(w, V.bytes(j, a), cap), W.observe(j, a) ++ Lane.lanes(4n, w)):
  +e = FixedRead.length_lanes(4n, w)
  Fixed.write32(j, a, w, cap, bound, canon,
    (%e : N.le(Nat.add(U32.to_nat(j), _), Cap.cap_at(cap)); fits), (%e : N.lt(Nat.add(Nat.add(U32.to_nat(j), _), 3n), bound); margin), wide)

def fixed32(+n: U32, +w: U32, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    vn: Field.valid(n), clean: W.canon(i, t), fits: Fit(i, Field.tag(n, 5) ++ Lane.lanes(4n, w), cap),
    room: Room(i, Field.tag(n, 5) ++ Lane.lanes(4n, w), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_field(n, P.Fixed32{w}, V.bytes(i, t), cap), W.observe(i, t) ++ (Field.tag(n, 5) ++ Lane.lanes(4n, w))):
  tagged(n, 5, i, t, Lane.lanes(4n, w), cap, bound, b => P.write_value(P.Fixed32{w}, b, cap), vn, clean, fits, room, wide,
    +j => +a => canon => fit => margin => fixed32_body(w, j, a, cap, bound, canon, fit, margin, wide))

def size_append(+i: U32, +l: String, +r: String, +k: Nat, e: {String.length(r) == k : Nat}) ->
    {Cap.size(i, l ++ r) == Nat.add(Cap.size(i, l), k) : Nat}:
  %Equal.sym(Nat, String.length(l ++ r), Nat.add(String.length(l), String.length(r)), Packed.length_append(l, r)) :
    {Nat.add(U32.to_nat(i), _) == Nat.add(Cap.size(i, l), k) : Nat}
  %e : {Nat.add(U32.to_nat(i), Nat.add(String.length(l), String.length(r))) == Nat.add(Cap.size(i, l), _) : Nat}
  Equal.sym(Nat, Nat.add(Cap.size(i, l), String.length(r)), Nat.add(U32.to_nat(i), Nat.add(String.length(l), String.length(r))), N.add_assoc(U32.to_nat(i), String.length(l), String.length(r)))

def fixed64_body(+h: U32, +l: U32, +j: U32, +a: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    canon: W.canon(j, a), fits: Fit(j, Lane.lanes(4n, l) ++ Lane.lanes(4n, h), cap),
    margin: Room(j, Lane.lanes(4n, l) ++ Lane.lanes(4n, h), bound), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_fixed64(P.Word64{h, l}, V.bytes(j, a), cap), W.observe(j, a) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h))):
  +x = Lane.lanes(4n, l)
  +y = Lane.lanes(4n, h)
  +u = U32.to_nat(j)
  +e : {Cap.size(j, x ++ y) == Nat.add(u, 8n) : Nat} =
    %Equal.sym(Nat, Cap.size(j, x ++ y), Nat.add(Cap.size(j, x), 4n), size_append(j, x, y, 4n, FixedRead.length_lanes(4n, h))) : {_ == Nat.add(u, 8n) : Nat}
    %Equal.sym(Nat, String.length(x), 4n, FixedRead.length_lanes(4n, l)) : {Nat.add(Nat.add(u, _), 4n) == Nat.add(u, 8n) : Nat}
    N.add_assoc(u, 4n, 4n)
  Fixed.write64(j, a, h, l, cap, bound, canon,
    (%e : N.le(_, Cap.cap_at(cap)); fits), (%e : N.lt(Nat.add(_, 3n), bound); margin), wide)

def fixed64(+n: U32, +h: U32, +l: U32, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    vn: Field.valid(n), clean: W.canon(i, t), fits: Fit(i, Field.tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h)), cap),
    room: Room(i, Field.tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h)), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_field(n, P.Fixed64{P.Word64{h, l}}, V.bytes(i, t), cap), W.observe(i, t) ++ (Field.tag(n, 1) ++ (Lane.lanes(4n, l) ++ Lane.lanes(4n, h)))):
  tagged(n, 1, i, t, Lane.lanes(4n, l) ++ Lane.lanes(4n, h), cap, bound, b => P.write_value(P.Fixed64{P.Word64{h, l}}, b, cap), vn, clean, fits, room, wide,
    +j => +a => canon => fit => margin => fixed64_body(h, l, j, a, cap, bound, canon, fit, margin, wide))

def blob_body(+len: U32, +part: Tree.Tree<U32>, +j: U32, +a: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    canon: W.canon(j, a), part_clean: W.canon(len, part),
    fits: Fit(j, Varint.wire(P.Word64{0, len}) ++ W.observe(len, part), cap),
    margin: Room(j, Varint.wire(P.Word64{0, len}) ++ W.observe(len, part), bound), wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_value(P.Blob{V.bytes(len, part)}, V.bytes(j, a), cap), W.observe(j, a) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, part))):
  +e = size_append(j, Varint.wire(P.Word64{0, len}), W.observe(len, part), U32.to_nat(len), W.observed_length(len, part))
  Blob.write(j, a, len, part, cap, bound,
    (%e : N.le(_, Cap.cap_at(cap)); fits), (%e : N.lt(Nat.add(_, 3n), bound); margin), canon, part_clean, wide)

def blob(+n: U32, +len: U32, +part: Tree.Tree<U32>, +i: U32, +t: Tree.Tree<U32>, +cap: U32, +bound: Nat,
    vn: Field.valid(n), clean: W.canon(i, t), part_clean: W.canon(len, part),
    fits: Fit(i, Field.tag(n, 2) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, part)), cap),
    room: Room(i, Field.tag(n, 2) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, part)), bound), +wide: N.le(bound, L.pow2(32n))) ->
    Cap.Encoded(P.write_field(n, P.Blob{V.bytes(len, part)}, V.bytes(i, t), cap), W.observe(i, t) ++ (Field.tag(n, 2) ++ (Varint.wire(P.Word64{0, len}) ++ W.observe(len, part)))):
  tagged(n, 2, i, t, Varint.wire(P.Word64{0, len}) ++ W.observe(len, part), cap, bound, b => P.write_value(P.Blob{V.bytes(len, part)}, b, cap), vn, clean, fits, room, wide,
    +j => +a => canon => fit => margin => blob_body(len, part, j, a, cap, bound, canon, part_clean, fit, margin, wide))
