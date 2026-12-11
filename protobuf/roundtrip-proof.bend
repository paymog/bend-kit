import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./field-wire-proof.bend as Field
import ./state-view-proof.bend as S
import ./varint-encode-proof.bend as V
import ./varint-wire-capacity-proof.bend as Cap
import ./wire-segment-proof.bend as Segment
import ./varint-wire-write-proof.bend as W
import ./encode-wire-proof.bend as Write
import ./decode-wire-proof.bend as Read

def Fits(+fs: List<&2, S.FieldView>, +cap: U32) -> Data:
  N.le(String.length(Field.bytes(fs)), Cap.cap_at(cap))

def Representable(-fs: List<&1, P.Field>, +cap: U32, +depth: Nat) -> Type:
  &v: List<&2, S.FieldView> -> &bound: Nat -> {S.reify(v) == fs : List<&1, P.Field>} &
    Field.Valid(v, depth) & Fits(v, cap) & N.lt(Nat.add(String.length(Field.bytes(v)), 3n), bound) & N.le(bound, L.pow2(32n))

def recover(fs: List<&1, P.Field>, +cap: U32, +d: Nat) -> Result<&2, &1, P.Error, List<&1, P.Field>>:
  Result.bind(&2, &1, P.Error, B.Bytes, List<&1, P.Field>, P.encode(fs, cap, d), b => P.decode(b, cap, d))

def from_witness(+v: List<&2, S.FieldView>, +cap: U32, +d: Nat, +bound: Nat, +fit: Fits(v, cap),
    room: N.lt(Nat.add(String.length(Field.bytes(v)), 3n), bound), wide: N.le(bound, L.pow2(32n)),
    valid: Field.Valid(v, d), encoded: Cap.Encoded(P.encode(S.reify(v), cap, d), Field.bytes(v))) ->
    {recover(S.reify(v), cap, d) == Done{S.reify(v)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (+n, (+t, (e, (+obs, clean)))) = encoded
  +size = Segment.size_observation(n, t, Field.bytes(v), obs)
  +fit_n : N.le(U32.to_nat(n), Cap.cap_at(cap)) = (%size : N.le(_, Cap.cap_at(cap)); fit)
  +room_n : N.lt(Nat.add(U32.to_nat(n), 3n), bound) = (%size : N.lt(Nat.add(_, 3n), bound); room)
  %Equal.sym(Result<&2, &1, P.Error, B.Bytes>, P.encode(S.reify(v), cap, d), Done{V.bytes(n, t)}, e) :
    {Result.bind(&2, &1, P.Error, B.Bytes, List<&1, P.Field>, _, b => P.decode(b, cap, d)) == Done{S.reify(v)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  Read.decode(v, n, t, d, cap, bound, fit_n, room_n, wide, valid, clean, obs)

def copied_plain(+n: U32, +tail: List<&2, S.FieldView>, +d: Nat, +vn: Field.valid(n),
    rest: Field.Valid(tail, d) & Field.Valid(tail, d)) ->
    (Field.valid(n) & Field.Valid(tail, d)) & (Field.valid(n) & Field.Valid(tail, d)):
  (a, b) = rest
  ((vn, a), (vn, b))

def copied_blob(+n: U32, +m: U32, +t: Tree.Tree<U32>, +tail: List<&2, S.FieldView>, +d: Nat, +vn: Field.valid(n), +canon: W.canon(m, t),
    rest: Field.Valid(tail, d) & Field.Valid(tail, d)) ->
    Field.Valid(Con{S.FBlob{n, m, t}, tail}, d) & Field.Valid(Con{S.FBlob{n, m, t}, tail}, d):
  (a, b) = rest
  ((vn, (canon, a)), (vn, (canon, b)))

def copied_group(+n: U32, +inner: List<&2, S.FieldView>, +tail: List<&2, S.FieldView>, +d: Nat, +vn: Field.valid(n),
    child: Field.Valid(inner, d) & Field.Valid(inner, d), rest: Field.Valid(tail, 1n+d) & Field.Valid(tail, 1n+d)) ->
    Field.Valid(Con{S.FGroup{n, inner}, tail}, 1n+d) & Field.Valid(Con{S.FGroup{n, inner}, tail}, 1n+d):
  (a, b) = child
  (c, e) = rest
  ((vn, (a, c)), (vn, (b, e)))

def copy_valid(fs: List<&2, S.FieldView>, +d: Nat, h: Field.Valid(fs, d)) -> Field.Valid(fs, d) & Field.Valid(fs, d):
  match fs d:
    case Nil{} _: (Unit{}, Unit{})
    case Con{S.FVarint{+n, w}, +tail} _:
      (vn, rest) = h
      copied_plain(n, tail, d, vn, copy_valid(tail, d, rest))
    case Con{S.FFixed32{+n, w}, +tail} _:
      (vn, rest) = h
      copied_plain(n, tail, d, vn, copy_valid(tail, d, rest))
    case Con{S.FFixed64{+n, w}, +tail} _:
      (vn, rest) = h
      copied_plain(n, tail, d, vn, copy_valid(tail, d, rest))
    case Con{S.FBlob{+n, +m, +t}, +tail} _:
      (vn, (canon, rest)) = h
      copied_blob(n, m, t, tail, d, vn, canon, copy_valid(tail, d, rest))
    case Con{S.FGroup{n, g}, tail} 0n:
      Empty.absurd(Field.Valid(Con{S.FGroup{n, g}, tail}, 0n) & Field.Valid(Con{S.FGroup{n, g}, tail}, 0n), h)
    case Con{S.FGroup{+n, +g}, +tail} 1n+ +p:
      (vn, (inner, rest)) = h
      copied_group(n, g, tail, p, vn, copy_valid(g, p, inner), copy_valid(tail, 1n+p, rest))

def model(+fs: List<&2, S.FieldView>, +cap: U32, +d: Nat, +bound: Nat, +fit: Fits(fs, cap),
    +room: N.lt(Nat.add(String.length(Field.bytes(fs)), 3n), bound), +wide: N.le(bound, L.pow2(32n)),
    both: Field.Valid(fs, d) & Field.Valid(fs, d)) ->
    {recover(S.reify(fs), cap, d) == Done{S.reify(fs)} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (h1, h2) = both
  from_witness(fs, cap, d, bound, fit, room, wide, h2, Write.encode(fs, d, cap, bound, h1, fit, room, wide))

def roundtrip(-fs: List<&1, P.Field>, +cap: U32, +d: Nat, h: Representable(fs, cap, d)) ->
    {recover(fs, cap, d) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}:
  (+v, (+bound, (eq, (valid, (+fit, (room, wide)))))) = h
  %eq : {recover(_, cap, d) == Done{_} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  model(v, cap, d, bound, fit, room, wide, copy_valid(v, d, valid))
