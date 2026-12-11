import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ./protobuf.bend as P
import ./state-view-proof.bend as S
import ./decode-trace-proof.bend as Trace
import ./field-wire-proof.bend as Field
import ./decode-ledger-proof.bend as Ledger
import ./wire-cursor-proof.bend as Window
import ./cursor-proof.bend as C

def Live(+root: Nat, +n: U32, +p: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>) -> Type:
  Ledger.ValidStack(root, d, st) & Field.Valid(a, d) & N.le(Ledger.spent(st, a), U32.to_nat(p)) & N.le(U32.to_nat(p), U32.to_nat(n))

def Next(+root: Nat, +n: U32, +t: Tree.Tree<U32>, r: Result<&2, &1, P.Error, P.DecodeState>) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{state}:
      &p: U32 -> &d: Nat -> &st: List<&2, S.FrameView> -> &a: List<&2, S.FieldView> ->
        {state == Trace.At(n, t, p, d, st, a) : P.DecodeState} & Live(root, n, p, d, st, a)

def Budget(+n: U32, +p: U32, +q: U32, +f: String) -> Type:
  N.le(Nat.add(String.length(f), U32.to_nat(p)), U32.to_nat(q)) & N.le(U32.to_nat(q), U32.to_nat(n))

def paid(+p: U32, +j: U32, +before: Nat, +next: Nat, +f: String,
    eq: {next == Nat.add(String.length(f), before) : Nat}, prev: N.le(before, U32.to_nat(p)), cost: N.le(Nat.add(String.length(f), U32.to_nat(p)), U32.to_nat(j))) ->
    N.le(next, U32.to_nat(j)):
  %Equal.sym(Nat, next, Nat.add(String.length(f), before), eq) : N.le(_, U32.to_nat(j))
  Ledger.spend(before, String.length(f), U32.to_nat(p), U32.to_nat(j), prev, cost)

def opened(d: Nat, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +num: U32, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>,
    vn: Field.valid(num), live: Live(root, n, p, d, st, a), budget: Budget(n, p, j, Field.tag(num, 3))) ->
    Next(root, n, t, P.decode.step.kind(3, C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(a), num)):
  match d:
    case 0n: Unit{}
    case 1n+ +q:
      (stack, (valid, (spend, inside))) = live
      (cost, bound) = budget
      +fr : List<&2, S.FrameView> = Con{S.FFrame{num, a, 1n+q}, st}
      +cnt = String.length(Field.tag(num, 3))
      (j, (q, (fr, (Nil{}, ({==}, (({==}, (vn, (valid, stack))), (Unit{},
        (Ledger.spend(Ledger.spent(st, a), cnt, U32.to_nat(p), U32.to_nat(j), spend, cost), bound))))))))

def parent_valid(+parent: Nat, +d: Nat, +num: U32, +a: List<&2, S.FieldView>, +outer: List<&2, S.FieldView>,
    +relation: {parent == 1n+d : Nat}, vn: Field.valid(num), inside: Field.Valid(a, d), previous: Field.Valid(outer, parent)) ->
    Field.Valid(Con{S.FGroup{num, Trace.accumulate(a, Nil{})}, outer}, parent):
  %Equal.sym(Nat, parent, 1n+d, relation) : Field.Valid(Con{S.FGroup{num, Trace.accumulate(a, Nil{})}, outer}, _)
  (vn, (Ledger.reverse_valid(a, Nil{}, d, inside, Unit{}),
    (%relation : Field.Valid(outer, _); previous)))

def close_matched(ok: Bool, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat, +par: Nat, +num: U32, +expected: U32,
    +st: List<&2, S.FrameView>, +outer: List<&2, S.FieldView>, +a: List<&2, S.FieldView>, e: {U32.is_eq(num, expected) == ok : Bool},
    live: Live(root, n, p, d, Con{S.FFrame{expected, outer, par}, st}, a), budget: Budget(n, p, j, Field.tag(num, 4))) ->
    Next(root, n, t, P.decode.step.close(ok, C.cursor(Window.at(n, t, j)), num, S.reify(outer), par, S.frames(st), S.reify(a))):
  match ok:
    case False{}: Unit{}
    case True{}:
      ((+relation, (valid_expected, (valid_outer, parents))), (valid_inner, (spend, inside))) = live
      (cost, bound) = budget
      +ei = Lane.is_eq_true(num, expected, e)
      +f : S.FieldView = S.FGroup{num, Trace.accumulate(a, Nil{})}
      +rest : List<&2, S.FieldView> = Con{f, outer}
      +before = Ledger.spent(Con{S.FFrame{num, outer, par}, st}, a)
      +next = Ledger.spent(st, rest)
      +vn : Field.valid(num) = (%Equal.sym(U32, num, expected, ei) : Field.valid(_); valid_expected)
      +prev : N.le(before, U32.to_nat(p)) =
        (%Equal.sym(U32, num, expected, ei) : N.le(Ledger.spent(Con{S.FFrame{_, outer, par}, st}, a), U32.to_nat(p)); spend)
      +eq : {P.decode.state(C.cursor(Window.at(n, t, j)), par, S.frames(st), Con{P.Field{num, P.Group{List.reverse(&1, P.Field, S.reify(a))}}, S.reify(outer)}) == Trace.At(n, t, j, par, st, rest) : P.DecodeState} =
        %Equal.sym(List<&1, P.Field>, List.reverse(&1, P.Field, S.reify(a)), S.reify(Trace.accumulate(a, Nil{})), Ledger.reverse_eq(a, Nil{})) :
          {P.decode.state(C.cursor(Window.at(n, t, j)), par, S.frames(st), Con{P.Field{num, P.Group{_}}, S.reify(outer)}) == Trace.At(n, t, j, par, st, rest) : P.DecodeState}
        {==}
      (j, (par, (st, (rest, (eq, (parents, (parent_valid(par, d, num, a, outer, relation, vn, valid_inner, valid_outer),
        (paid(p, j, before, next, Field.tag(num, 4), Ledger.close_spent(num, par, st, outer, a), prev, cost), bound))))))))

def closed(st: List<&2, S.FrameView>, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat, +num: U32, +a: List<&2, S.FieldView>,
    live: Live(root, n, p, d, st, a), budget: Budget(n, p, j, Field.tag(num, 4))) ->
    Next(root, n, t, P.decode.step.kind(4, C.cursor(Window.at(n, t, j)), d, S.frames(st), S.reify(a), num)):
  match st:
    case Nil{}: Unit{}
    case Con{S.FFrame{+expected, outer, par}, tail}:
      close_matched(U32.is_eq(num, expected), root, n, t, p, j, d, par, num, expected, tail, outer, a, {==}, live, budget)

def leaf(+root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +j: U32, +d: Nat,
    +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +f: S.FieldView,
    stack: Ledger.ValidStack(root, d, st), valid: Field.Valid(Con{f, a}, d),
    prev: N.le(Ledger.spent(st, a), U32.to_nat(p)), budget: Budget(n, p, j, Ledger.wire(f))) ->
    Next(root, n, t, Done{Trace.At(n, t, j, d, st, Con{f, a})}):
  (cost, bound) = budget
  (j, (d, (st, (Con{f, a}, ({==}, (stack, (valid,
    (paid(p, j, Ledger.spent(st, a), Ledger.spent(st, Con{f, a}), Ledger.wire(f), Ledger.push_spent(f, st, a), prev, cost), bound))))))))
