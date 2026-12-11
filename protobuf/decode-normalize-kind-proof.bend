import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./state-view-proof.bend as S
import ./wire-cursor-proof.bend as Window
import ./field-wire-proof.bend as Field
import ./decode-normalize-step-proof.bend as Step
import ./decode-normalize-leaf-proof.bend as Leaf
import ./group-proof.bend as Group

def kind(a: Bool, b: Bool, c: Bool, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat, +st: List<&2, S.FrameView>, +acc: List<&2, S.FieldView>, +num: U32, +bound: Nat,
    hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound),
    valid: Field.valid(num), live: Step.Live(root, n, p, d, st, acc), cost: Step.Budget(n, p, j, Field.tag(num, Group.low_kind(a, b, c)))) ->
    Step.Next(root, n, t, P.decode.step.kind(Group.low_kind(a, b, c), C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(acc), num)):
  match a b c:
    case False{} False{} False{}: Leaf.varint(root, n, t, p, j, d, st, acc, num, valid, live, cost)
    case True{} False{} False{}: Leaf.fixed64(root, n, t, p, j, d, st, acc, num, valid, live, cost)
    case False{} True{} False{}: Leaf.blob(root, n, t, p, j, d, st, acc, num, bound, hu, room, valid, live, cost)
    case True{} True{} False{}: Step.opened(d, root, n, t, p, j, num, st, acc, valid, live, cost)
    case False{} False{} True{}: Step.closed(st, root, n, t, p, j, d, num, acc, live, cost)
    case True{} False{} True{}: Leaf.fixed32(root, n, t, p, j, d, st, acc, num, valid, live, cost)
    case False{} True{} True{}: Unit{}
    case True{} True{} True{}: Unit{}

def dispatch(lo: U32, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat, +st: List<&2, S.FrameView>, +acc: List<&2, S.FieldView>, +num: U32, +bound: Nat,
    hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), valid: Field.valid(num), live: Step.Live(root, n, p, d, st, acc)) ->
    Step.Budget(n, p, j, Field.tag(num, U32.and(lo, 7))) ->
      Step.Next(root, n, t, P.decode.step.kind(U32.and(lo, 7), C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(acc), num)):
  U32{WCon{+a, WCon{+b, WCon{+c, +tail}}}} = lo
  +w : U32 = U32{WCon{a, WCon{b, WCon{c, tail}}}}
  %Equal.sym(U32, U32.and(w, 7), Group.low_kind(a, b, c), Group.masked_kind(a, b, c, tail)) :
    (Step.Budget(n, p, j, Field.tag(num, _)) ->
      Step.Next(root, n, t, P.decode.step.kind(_, C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(acc), num)))
  cost => kind(a, b, c, root, n, t, p, j, d, st, acc, num, bound, hu, room, valid, live, cost)
