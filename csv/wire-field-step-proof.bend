import Base
import ./csv.bend as C
import ./field-delimiter-proof.bend as D
import ./scan-field-proof.bend as F
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ./wire-field-proof.bend as W
import ../lemmas/array.bend as T

def scan(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    ok: W.Allowed(q, s), tape: R.Tape(t, len, i, W.text(q, s) ++ rest)) ->
    F.Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, W.text(q, s), rest, D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp)):
  %D.same(q, s, i, sp) : F.Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, W.text(q, s), rest, _)
  W.scan(q, s, rest, f, t, len, i, sp, ok, tape)

def Comma(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>) -> Data:
  +k = D.cursor(q, s, i)
  +j = U32.add(k, 1)
  +p = D.span(D.at(q, s, i), k)
  +Sigma<R.Tape(t, len, j, rest), _ => F.SameRun(Nat.add(String.length(W.text(q, s)), 1n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp},
    f, j, S.At{C.SStart{}, j, False{}, p <> sp})>

def comma.link(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    before: F.SameRun(Nat.add(String.length(W.text(q,s)), 1n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp},
      1n+f, D.cursor(q, s, i), D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp)),
    mark: S.ReadStep(f, t, len, D.cursor(q, s, i), D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp), 44, rest,
      S.run(f, t, len, U32.add(D.cursor(q, s, i), 1), S.At{C.SStart{}, U32.add(D.cursor(q, s, i), 1), False{}, D.span(D.at(q, s, i), D.cursor(q, s, i)) <> sp}))) ->
    Comma(q, s, rest, f, t, len, i, sp):
  (tape, after, _) = mark
  +k = D.cursor(q, s, i)
  +j = U32.add(k, 1)
  +e = D.at(q, s, i)
  (tape, Equal.trans(Array<U32> & C.Scan,
    S.run(Nat.add(String.length(W.text(q, s)), 1n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp}),
    S.run(1n+f, t, len, k, D.ctx(e, k, sp)), S.run(f, t, len, j, S.At{C.SStart{}, j, False{}, D.span(e, k) <> sp}), before, after))

def comma.after(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    got: F.Consumed(1n+f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, W.text(q, s), SCon{Chr{44}, rest},
      D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp))) -> Comma(q, s, rest, f, t, len, i, sp):
  (tape, before) = got
  comma.link(q, s, rest, f, t, len, i, sp, before, D.comma(D.at(q, s, i), D.cursor(q, s, i), f, t, len, sp, rest, tape))

def comma(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    ok: W.Allowed(q, s), tape: R.Tape(t, len, i, W.text(q, s) ++ SCon{Chr{44}, rest})) -> Comma(q, s, rest, f, t, len, i, sp):
  comma.after(q, s, rest, f, t, len, i, sp, scan(q, s, SCon{Chr{44}, rest}, 1n+f, t, len, i, sp, ok, tape))

def Line(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>) -> Data:
  +k = D.cursor(q, s, i)
  +j = U32.add(U32.add(k, 1), 1)
  +Sigma<R.Tape(t, len, j, rest), _ =>
    {S.run(Nat.add(String.length(W.text(q, s)), 2n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp}) ==
      (T.reify(U32, t), C.SRow{D.rows(D.at(q, s, i), k, sp), j}) : Array<U32> & C.Scan}>

def line.link(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    before: F.SameRun(Nat.add(String.length(W.text(q,s)), 2n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp},
      2n+f, D.cursor(q, s, i), D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp)),
    mark: D.Finished(f, t, len, D.cursor(q, s, i), D.at(q, s, i), sp, rest)) -> Line(q, s, rest, f, t, len, i, sp):
  (tape, after) = mark
  +k = D.cursor(q, s, i)
  +e = D.at(q, s, i)
  (tape, Equal.trans(Array<U32> & C.Scan,
    S.run(Nat.add(String.length(W.text(q, s)), 2n+f), t, len, i, S.At{C.SStart{}, i, False{}, sp}),
    S.run(2n+f, t, len, k, D.ctx(e, k, sp)), (T.reify(U32, t), C.SRow{D.rows(e, k, sp), U32.add(U32.add(k, 1), 1)}), before, after))

def line.after(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    got: F.Consumed(2n+f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, W.text(q, s), SCon{Chr{13}, SCon{Chr{10}, rest}},
      D.ctx(D.at(q, s, i), D.cursor(q, s, i), sp))) -> Line(q, s, rest, f, t, len, i, sp):
  (tape, before) = got
  line.link(q, s, rest, f, t, len, i, sp, before, D.end(D.at(q, s, i), D.cursor(q, s, i), f, t, len, sp, rest, tape))

def line(+q: Bool, +s: String, +rest: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    ok: W.Allowed(q, s), tape: R.Tape(t, len, i, W.text(q, s) ++ SCon{Chr{13}, SCon{Chr{10}, rest}})) -> Line(q, s, rest, f, t, len, i, sp):
  line.after(q, s, rest, f, t, len, i, sp, scan(q, s, SCon{Chr{13}, SCon{Chr{10}, rest}}, 2n+f, t, len, i, sp, ok, tape))
