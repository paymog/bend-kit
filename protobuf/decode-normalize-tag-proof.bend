import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as Model
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./state-view-proof.bend as S
import ./wire-cursor-proof.bend as Window
import ./field-wire-proof.bend as Field
import ./decode-normalize-step-proof.bend as Step
import ./decode-normalize-kind-proof.bend as Kind
import ./varint-roundtrip-proof.bend as Varint
import ./varint-decode-proof.bend as V
import ./varint-consumed-proof.bend as Measure
import ./varint-normalize-proof.bend as Norm

def accept_tag(ok: Bool, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    +hi: U32, +lo: U32, +bound: Nat, hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    +e: {Bool.and(U32.is_zero(hi), P.valid_number(U32.shrn(lo, 3n))) == ok : Bool}, live: Step.Live(root, n, p, d, st, a),
    cost: Step.Budget(n, p, j, Varint.wire(P.Word64{hi, lo}))) ->
    Step.Next(root, n, t, P.decode.step.valid(ok, U32.and(lo, 7), C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(a), U32.shrn(lo, 3n))):
  match ok:
    case False{}: Unit{}
    case True{}:
      (paid, inside) = cost
      +num = U32.shrn(lo, 3n)
      +k = U32.and(lo, 7)
      +vn = Model.and_right(U32.is_zero(hi), P.valid_number(num), e)
      +z = Model.and_left(U32.is_zero(hi), P.valid_number(num), e)
      +eq = Norm.tag_word(hi, lo, z)
      Kind.dispatch(lo, root, n, t, p, j, d, st, a, num, bound, hu, room, vn, live,
        ((%Equal.sym(P.Word64, Field.tag_word(num, k), P.Word64{hi, lo}, eq) : N.le(Nat.add(String.length(Varint.wire(_)), U32.to_nat(p)), U32.to_nat(j)); paid), inside))

def via(+d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, r: Result<&2, &1, P.Error, B.Cursor & P.Word64>) ->
    Result<&2, &1, P.Error, P.DecodeState>:
  do Result<&2, &1, P.Error, P.DecodeState>:
    w : B.Cursor & P.Word64 <- r
    P.decode.step.tag(d, S.frames(st), S.reify(a), w)

def measured(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +bound: Nat,
    hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), r: V.Read, h: Measure.Size(n, t, p, r), live: Step.Live(root, n, p, d, st, a)) ->
    Step.Next(root, n, t, via(d, st, a, V.view(r))):
  match r:
    case V.VFail{e}: Unit{}
    case V.VRead{+end, P.Word64{+hi, +lo}}:
      (+j, (window, (progress, (inside, cost)))) = h
      %Equal.sym(C.PbWindow, end, Window.at(n, t, j), window) : Step.Next(root, n, t, via(d, st, a, V.view(V.VRead{_, P.Word64{hi, lo}})))
      accept_tag(Bool.and(U32.is_zero(hi), P.valid_number(U32.shrn(lo, 3n))), root, n, t, p, j, d, st, a, hi, lo, bound, hu, room, {==}, live, (cost, inside))

def step(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +bound: Nat,
    hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), live: Step.Live(root, n, p, d, st, a)) ->
    Step.Next(root, n, t, P.decode.step(C.cursor(Window.at(n, t, p)), d, S.frames(st), S.reify(a))):
  +w = Window.at(n, t, p)
  +r = Measure.run(5n, n, t, p, 0, 4, 15, P.Word64{0, 0})
  %Equal.sym(Result<&2, &1, P.Error, B.Cursor & P.Word64>, P.read_varint32(C.cursor(w)), V.view(r), V.read(5n, 4, 15, w)) :
    Step.Next(root, n, t, via(d, st, a, _))
  measured(root, n, t, p, d, st, a, bound, hu, room, r, Measure.size(5n, n, t, p, 4, 15, {==}), live)
