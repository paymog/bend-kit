import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ./protobuf.bend as P
import ./cursor-proof.bend as C
import ./state-view-proof.bend as S
import ./wire-cursor-proof.bend as Window
import ./field-wire-proof.bend as Field
import ./decode-ledger-proof.bend as Ledger
import ./decode-trace-proof.bend as Trace
import ./decode-normalize-step-proof.bend as Step
import ./decode-normalize-tag-proof.bend as Tag
import ./decode-depth-proof.bend as Decode

def Accepted(+root: Nat, +n: U32, r: Result<&2, &1, P.Error, List<&1, P.Field>>) -> Type:
  match r:
    case Fail{e}: Unit
    case Done{fields}:
      &fs: List<&2, S.FieldView> -> {S.reify(fs) == fields : List<&1, P.Field>} &
        Field.Valid(fs, root) & N.le(Ledger.size(fs), U32.to_nat(n))

def finish(st: List<&2, S.FrameView>, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +d: Nat, +a: List<&2, S.FieldView>, +fuel: Nat,
    h: Step.Live(root, n, p, d, st, a)) ->
    Accepted(root, n, P.decode.go(1n+fuel, P.DecodeState{True{}, C.cursor(Window.at(n, t, p)), d, S.frames(st), S.reify(a)})):
  match st:
    case Con{S.FFrame{num, outer, parent}, rest}: Unit{}
    case Nil{}:
      (depth, (valid, (spent, cursor))) = h
      +fs = Trace.accumulate(a, Nil{})
      +k = Ledger.size(a)
      +sz = Equal.trans(Nat, Ledger.size(fs), Nat.add(k, 0n), k, Ledger.reverse_size(a, Nil{}), N.add_zero(k))
      +limit : N.le(Ledger.size(fs), U32.to_nat(n)) =
        %Equal.sym(Nat, Ledger.size(fs), k, sz) : N.le(_, U32.to_nat(n))
        N.le_trans(k, U32.to_nat(p), U32.to_nat(n), (%N.add_zero(k) : N.le(_, U32.to_nat(p)); spent), cursor)
      (fs, (Equal.sym(List<&1, P.Field>, List.reverse(&1, P.Field, S.reify(a)), S.reify(fs), Ledger.reverse_eq(a, Nil{})),
        ((%depth : Field.Valid(fs, _); Ledger.reverse_valid(a, Nil{}, d, valid, Unit{})), limit)))

def resume(r: Result<&2, &1, P.Error, P.DecodeState>, +fuel: Nat, +root: Nat, +n: U32, +t: Tree.Tree<U32>, h: Step.Next(root, n, t, r),
    rec: @+p: U32 -> @+d: Nat -> @+st: List<&2, S.FrameView> -> @+a: List<&2, S.FieldView> -> Step.Live(root, n, p, d, st, a) ->
      Accepted(root, n, P.decode.go(fuel, Trace.At(n, t, p, d, st, a)))) -> Accepted(root, n, Decode.run(fuel, r)):
  match r:
    case Fail{e}: Unit{}
    case Done{s}:
      (+p, (+d, (+st, (+a, (eq, live))))) = h
      %Equal.sym(P.DecodeState, s, Trace.At(n, t, p, d, st, a), eq) : Accepted(root, n, P.decode.go(fuel, _))
      rec(p, d, st, a, live)

def at(empty: Bool, +fuel: Nat, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +bound: Nat,
    +hu: N.le(bound, L.pow2(32n)), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), h: Step.Live(root, n, p, d, st, a),
    rec: @+i: U32 -> @+v: Nat -> @+s: List<&2, S.FrameView> -> @+fs: List<&2, S.FieldView> -> Step.Live(root, n, i, v, s, fs) ->
      Accepted(root, n, P.decode.go(fuel, Trace.At(n, t, i, v, s, fs)))) ->
    Accepted(root, n, P.decode.go(1n+fuel, P.DecodeState{empty, C.cursor(Window.at(n, t, p)), d, S.frames(st), S.reify(a)})):
  match empty:
    case True{}: finish(st, root, n, t, p, d, a, fuel, h)
    case False{}:
      resume(P.decode.step(C.cursor(Window.at(n, t, p)), d, S.frames(st), S.reify(a)), fuel, root, n, t,
        Tag.step(root, n, t, p, d, st, a, bound, hu, room, h), rec)

def go(fuel: Nat, +root: Nat, +n: U32, +t: Tree.Tree<U32>, +p: U32, +d: Nat, +st: List<&2, S.FrameView>, +a: List<&2, S.FieldView>, +bound: Nat,
    +hu: N.le(bound, L.pow2(32n)), +room: N.lt(Nat.add(U32.to_nat(n), 3n), bound), h: Step.Live(root, n, p, d, st, a)) ->
    Accepted(root, n, P.decode.go(fuel, Trace.At(n, t, p, d, st, a))):
  match fuel:
    case 0n: Unit{}
    case 1n+ +k:
      at(U32.is_ge(p, n), k, root, n, t, p, d, st, a, bound, hu, room, h,
        +i => +v => +s => +fs => h2 => go(k, root, n, t, i, v, s, fs, bound, hu, room, h2))

def start(+d: Nat, +n: U32, +t: Tree.Tree<U32>, +bound: Nat, hu: N.le(bound, L.pow2(32n)), room: N.lt(Nat.add(U32.to_nat(n), 3n), bound)) ->
    Accepted(d, n, P.decode.go(1n+U32.to_nat(n), P.decode.state(B.Cursor.new(B.Bytes{n, Tree.reify(U32, t)}), d, Nil{}, Nil{}))):
  go(1n+U32.to_nat(n), d, n, t, 0, d, Nil{}, Nil{}, bound, hu, room, ({==}, (Unit{}, ({==}, N.zero_le(U32.to_nat(n))))))
