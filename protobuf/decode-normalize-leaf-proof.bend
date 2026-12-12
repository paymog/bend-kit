import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ./protobuf.bend as P
import ./state-view-proof.bend as S
import ./cursor-proof.bend as C
import ./wire-cursor-proof.bend as Window
import ./decode-ledger-proof.bend as Ledger
import ./decode-normalize-step-proof.bend as Step
import ./field-wire-proof.bend as Field
import ./varint-decode-proof.bend as V
import ./varint-consumed-proof.bend as Measure
import ./varint-roundtrip-proof.bend as Varint
import ./varint-wire-write-proof.bend as W
import ./fixed-read-proof.bend as Fixed
import ./fixed-consumed-proof.bend as Width
import ./blob-read-proof.bend as Blob
import ./blob-normalize-proof.bend as BlobBudget

def using(~A: Type, ~convert: (B.Cursor & A) -> Result<&2, &1, P.Error, B.Cursor & P.Value>, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +num: U32, r: Result<&2, &1, P.Error, B.Cursor & A>) -> Result<&2, &1, P.Error, P.DecodeState>:
  do Result<&2, &1, P.Error, P.DecodeState>:
    r2 : B.Cursor & P.Value <- (do Result<&2, &1, P.Error, B.Cursor & P.Value>:
      r1 : B.Cursor & A <- r
      convert(r1))
    P.decode.step.value(d, S.frames(st), S.reify(a), num, r2)

def varint_result(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +num: U32, r: V.Read, budget: Measure.Size(n, t, q, r), vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a),
    tag: Step.Budget(n, p, q, Field.tag(num, 0))) ->
    Step.Next(root, n, t, using(~P.Word64, ~P.read_value.varint, d, st, a, num, V.view(r))):
  match r:
    case V.VFail{e}: Unit{}
    case V.VRead{+end, +w}:
      (+j, (window, (progress, (inside, body)))) = budget
      (stack, (valid, (spent, at))) = live
      (cost, q_fit) = tag
      %Equal.sym(C.PbWindow, end, Window.at(n, t, j), window) :
        Step.Next(root, n, t, using(~P.Word64, ~P.read_value.varint, d, st, a, num, V.view(V.VRead{_, w})))
      Step.leaf(root, n, t, p, j, d, st, a, S.FVarint{num, w}, stack, (vn, valid), spent,
        (Ledger.joined_cost(Field.tag(num, 0), Varint.wire(w), U32.to_nat(p), U32.to_nat(q), U32.to_nat(j), cost, body), inside))

def varint(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +num: U32,
    vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a), tag: Step.Budget(n, p, q, Field.tag(num, 0))) ->
    Step.Next(root, n, t, P.decode.step.kind(0, C.cursor(Window.at(n, t, q)), d, S.frames(st), S.reify(a), num)):
  +c = Window.at(n, t, q)
  +r = Measure.run(10n, n, t, q, 0, 9, 1, P.Word64{0, 0})
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint(C.cursor(c)), V.view(r), V.read(10n, 9, 1, c)) :
    Step.Next(root, n, t, using(~P.Word64, ~P.read_value.varint, d, st, a, num, _))
  varint_result(root, n, t, p, q, d, st, a, num, r, Measure.size(10n, n, t, q, 9, 1, {==}), vn, live, tag)

def fixed_size(+wire: String, +q: U32, +j: U32, +k: Nat, len: {String.length(wire) == k : Nat},
    consumed: {U32.to_nat(j) == Nat.add(U32.to_nat(q), k) : Nat}) -> N.le(Nat.add(String.length(wire), U32.to_nat(q)), U32.to_nat(j)):
  +p = U32.to_nat(q)
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(p, k), consumed) : N.le(Nat.add(String.length(wire), p), _)
  %Equal.sym(Nat, String.length(wire), k, len) : N.le(Nat.add(_, p), Nat.add(p, k))
  %N.add_comm(k, p) : N.le(Nat.add(k, p), _)
  N.le_refl(Nat.add(k, p))

def fixed32_result(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +num: U32, r: Fixed.Fixed<U32>, span: Width.Size(~U32, 4n, n, t, q, r), vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a),
    tag: Step.Budget(n, p, q, Field.tag(num, 5))) ->
    Step.Next(root, n, t, using(~U32, ~P.read_value.fixed32, d, st, a, num, Fixed.view(~U32, r))):
  match r:
    case Fixed.FixedFail{}: Unit{}
    case Fixed.FixedRead{+end, +w}:
      (+j, (window, (span_eq, inside))) = span
      (stack, (valid, (spent, at))) = live
      (cost, q_fit) = tag
      +body = Lane.lanes(4n, w)
      %Equal.sym(C.PbWindow, end, Window.at(n, t, j), window) :
        Step.Next(root, n, t, using(~U32, ~P.read_value.fixed32, d, st, a, num, Fixed.view(~U32, Fixed.FixedRead{_, w})))
      Step.leaf(root, n, t, p, j, d, st, a, S.FFixed32{num, w}, stack, (vn, valid), spent,
        (Ledger.joined_cost(Field.tag(num, 5), body, U32.to_nat(p), U32.to_nat(q), U32.to_nat(j), cost, fixed_size(body, q, j, 4n, {==}, span_eq)), inside))

def fixed32(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +num: U32,
    vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a), tag: Step.Budget(n, p, q, Field.tag(num, 5))) ->
    Step.Next(root, n, t, P.decode.step.kind(5, C.cursor(Window.at(n, t, q)), d, S.frames(st), S.reify(a), num)):
  +c = Window.at(n, t, q)
  +r = Width.read32(n, t, q)
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & U32>, P.read32(C.cursor(c)), Fixed.view(~U32, r), Fixed.fixed32(c)) :
    Step.Next(root, n, t, using(~U32, ~P.read_value.fixed32, d, st, a, num, _))
  fixed32_result(root, n, t, p, q, d, st, a, num, r, Width.size32(n, t, q), vn, live, tag)

def fixed64_result(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +num: U32, r: Fixed.Fixed<P.Word64>, span: Width.Size(~P.Word64, 8n, n, t, q, r), vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a),
    tag: Step.Budget(n, p, q, Field.tag(num, 1))) ->
    Step.Next(root, n, t, using(~P.Word64, ~P.read_value.fixed64, d, st, a, num, Fixed.view(~P.Word64, r))):
  match r:
    case Fixed.FixedFail{}: Unit{}
    case Fixed.FixedRead{+end, P.Word64{+h, +l}}:
      (+j, (window, (span_eq, inside))) = span
      (stack, (valid, (spent, at))) = live
      (cost, q_fit) = tag
      +body = Lane.lanes(4n, l) ++ Lane.lanes(4n, h)
      %Equal.sym(C.PbWindow, end, Window.at(n, t, j), window) :
        Step.Next(root, n, t, using(~P.Word64, ~P.read_value.fixed64, d, st, a, num, Fixed.view(~P.Word64, Fixed.FixedRead{_, P.Word64{h, l}})))
      Step.leaf(root, n, t, p, j, d, st, a, S.FFixed64{num, P.Word64{h, l}}, stack, (vn, valid), spent,
        (Ledger.joined_cost(Field.tag(num, 1), body, U32.to_nat(p), U32.to_nat(q), U32.to_nat(j), cost, fixed_size(body, q, j, 8n, {==}, span_eq)), inside))

def fixed64(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +num: U32,
    vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a), tag: Step.Budget(n, p, q, Field.tag(num, 1))) ->
    Step.Next(root, n, t, P.decode.step.kind(1, C.cursor(Window.at(n, t, q)), d, S.frames(st), S.reify(a), num)):
  +c = Window.at(n, t, q)
  +r = Fixed.full(Width.read32(n, t, q))
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read64(C.cursor(c)), Fixed.view(~P.Word64, r), Fixed.fixed64(c)) :
    Step.Next(root, n, t, using(~P.Word64, ~P.read_value.fixed64, d, st, a, num, _))
  fixed64_result(root, n, t, p, q, d, st, a, num, r, Width.size64(n, t, q), vn, live, tag)

def blob_result(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +num: U32, r: Blob.BlobRead, budget: BlobBudget.Budget(n, t, q, r), vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a),
    tag: Step.Budget(n, p, q, Field.tag(num, 2))) ->
    Step.Next(root, n, t, using(~B.Bytes, ~P.read_value.blob, d, st, a, num, Blob.view(r))):
  match r:
    case Blob.SliceFail{e}: Unit{}
    case Blob.SliceRead{+end, +len, +data}:
      (+j, (window, (clean, (inside, body)))) = budget
      (stack, (valid, (spent, at))) = live
      (cost, q_fit) = tag
      +wire = Varint.wire(P.Word64{0, len}) ++ W.observe(len, data)
      %Equal.sym(C.PbWindow, end, Window.at(n, t, j), window) :
        Step.Next(root, n, t, using(~B.Bytes, ~P.read_value.blob, d, st, a, num, Blob.view(Blob.SliceRead{_, len, data})))
      Step.leaf(root, n, t, p, j, d, st, a, S.FBlob{num, len, data}, stack, (vn, (clean, valid)), spent,
        (Ledger.joined_cost(Field.tag(num, 2), wire, U32.to_nat(p), U32.to_nat(q), U32.to_nat(j), cost, body), inside))

def blob(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +q: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +num: U32, +bound: Nat,
    hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    vn: Field.valid(num), live: Step.Live(root, n, p, d, st, a), tag: Step.Budget(n, p, q, Field.tag(num, 2))) ->
    Step.Next(root, n, t, P.decode.step.kind(2, C.cursor(Window.at(n, t, q)), d, S.frames(st), S.reify(a), num)):
  +c = Window.at(n, t, q)
  +r = Blob.word(Measure.run(5n, n, t, q, 0, 4, 15, P.Word64{0, 0}))
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & B.Bytes>, P.read_blob(C.cursor(c)), Blob.view(r), Blob.exact(c)) :
    Step.Next(root, n, t, using(~B.Bytes, ~P.read_value.blob, d, st, a, num, _))
  blob_result(root, n, t, p, q, d, st, a, num, r, BlobBudget.budget(n, t, q, bound, hu, room), vn, live, tag)
