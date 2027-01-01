import Base
import ./csv.bend as C
import ./field-delimiter-proof.bend as D
import ./field-placement-proof.bend as Position
import ./quote-octets-proof.bend as Oct
import ./row-cut-proof.bend as Cut
import ./row-place-proof.bend as Place
import ./scan-field-proof.bend as F
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ./wire-field-proof.bend as W
import ./wire-field-step-proof.bend as Step
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Scanned(+len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +sp: List<&2, C.Span>, +source: String, +tail: String, +rev: List<&2, String>) -> Type:
  &j: U32 -> &pre: String -> &finished: List<&2, C.Span> ->
    Place.Place(len, t, lim, j, pre, tail) & R.Tape(t, len, j, tail) & Cut.Layout(len, t, finished, rev) &
    {S.run(1n+String.length(source), t, len, i, S.At{C.SStart{}, i, False{}, sp}) == (T.reify(U32, t), C.SRow{finished, j}) : Array<U32> & C.Scan}

def fuel(+a: String, +b: String) -> {1n+String.length(a ++ b) == Nat.add(String.length(a), 1n+String.length(b)) : Nat}:
  +x = String.length(a)
  +y = String.length(b)
  Equal.trans(Nat, 1n+String.length(a ++ b), 1n+Nat.add(x, y), Nat.add(x, 1n+y),
    Equal.cong(Nat, Nat, n => 1n+n, String.length(a ++ b), Nat.add(x, y), P.length_append(a, b)),
    Equal.sym(Nat, Nat.add(x, 1n+y), 1n+Nat.add(x, y), N.add_succ(x, y)))

def finish(+q: Bool, +s: String, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +sp: List<&2, C.Span>, +rev: List<&2, String>,
    +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s),
    +all: Place.Place(len, t, lim, i, pre, W.text(q, s) ++ ("\r\n" ++ tail)),
    +row_end: {D.rows(D.at(q, s, i), D.cursor(q, s, i), sp) == D.span(D.at(q, s, i), D.cursor(q, s, i)) <> sp : List<&2, C.Span>},
    hist: Cut.Layout(len, t, sp, rev), line: Step.Line(q, s, tail, 1n+String.length(tail), t, len, i, sp)) ->
    Scanned(len, t, lim, i, sp, W.text(q, s) ++ ("\r\n" ++ tail), tail, s <> rev):
  (tape, eq) = line
  +w = W.text(q, s)
  +k = D.cursor(q, s, i)
  +j = U32.add(U32.add(k, 1), 1)
  +e = D.at(q, s, i)
  +finish = D.rows(e, k, sp)
  +p = D.span(e, k)
  +layout = Cut.push(len, t, p, s, sp, rev, hist, Position.field(q, s, pre, "\r\n" ++ tail, i, len, t, lim, hu, oct, all))
  ((j : U32), (pre ++ w) ++ "\r\n", finish,
    Place.move(k, len, t, pre ++ w, "\r\n", tail, lim, hu, Place.move(i, len, t, pre, w, "\r\n" ++ tail, lim, hu, all)), tape,
    (%Equal.sym(List<&2, C.Span>, finish, p <> sp, row_end) : Cut.Layout(len, t, _, s <> rev); layout),
    (%Equal.sym(Nat, 1n+String.length(w ++ ("\r\n" ++ tail)), Nat.add(String.length(w), 1n+String.length("\r\n" ++ tail)), fuel(w, "\r\n" ++ tail)) :
      {S.run(_, t, len, i, S.At{C.SStart{}, i, False{}, sp}) == (T.reify(U32, t), C.SRow{finish, j}) : Array<U32> & C.Scan}; eq))

def pass(+q: Bool, +s: String, +source: String, +tail: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32, +sp: List<&2, C.Span>, +rev: List<&2, String>,
    before: F.SameRun(Nat.add(String.length(W.text(q, s)), 2n+String.length(source)), t, len, i, S.At{C.SStart{}, i, False{}, sp},
      1n+String.length(source), U32.add(D.cursor(q, s, i), 1),
      S.At{C.SStart{}, U32.add(D.cursor(q, s, i), 1), False{}, D.span(D.at(q, s, i), D.cursor(q, s, i)) <> sp}),
    next: Scanned(len, t, lim, U32.add(D.cursor(q, s, i), 1), D.span(D.at(q, s, i), D.cursor(q, s, i)) <> sp, source, tail, rev)) ->
    Scanned(len, t, lim, i, sp, W.text(q, s) ++ SCon{Chr{44}, source}, tail, rev):
  (+j, +pre, +finished, at_end, tape, layout, finish) = next
  +w = W.text(q, s)
  +k = U32.add(D.cursor(q, s, i), 1)
  +p = D.span(D.at(q, s, i), D.cursor(q, s, i))
  (j, pre, finished, at_end, tape, layout,
    (%Equal.sym(Nat, 1n+String.length(w ++ SCon{Chr{44}, source}), Nat.add(String.length(w), 2n+String.length(source)), fuel(w, SCon{Chr{44}, source})) :
      {S.run(_, t, len, i, S.At{C.SStart{}, i, False{}, sp}) == (T.reify(U32, t), C.SRow{finished, j}) : Array<U32> & C.Scan};
      Equal.trans(Array<U32> & C.Scan,
        S.run(Nat.add(String.length(w), 2n+String.length(source)), t, len, i, S.At{C.SStart{}, i, False{}, sp}),
        S.run(1n+String.length(source), t, len, k, S.At{C.SStart{}, k, False{}, p <> sp}), (T.reify(U32, t), C.SRow{finished, j}), before, finish)))
