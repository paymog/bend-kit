import Base
import ./csv.bend as C
import ./roundtrip-model.bend as M
import ./scan-quoted-proof.bend as Q
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ./wire-field-proof.bend as W
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T

type FieldEnd is Data:
  Blank{}
  Plain{start: U32}
  Quoted{start: U32, esc: Bool}

def unquoted(s: String, +i: U32) -> FieldEnd:
  match s:
    case SNil{}: Blank{}
    case SCon{_, _}: Plain{i}

def at(q: Bool, +s: String, +i: U32) -> FieldEnd:
  match q:
    case True{}: Quoted{U32.add(i, 1), Q.end.esc(False{}, Q.xs.tail(M.chunks(s)))}
    case False{}: unquoted(s, i)

def ctx(e: FieldEnd, +k: U32, +sp: List<&2, C.Span>) -> S.Context:
  match e:
    case Blank{}: S.At{C.SStart{}, k, False{}, sp}
    case Plain{+i}: S.At{C.SUnq{}, i, False{}, sp}
    case Quoted{+i, +esc}: S.At{C.SQQ{}, i, esc, sp}

def cursor(+q: Bool, +s: String, +i: U32) -> U32:
  Packed.advance(String.length(W.text(q, s)), i)

def plain.same(+s: String, +i: U32, +sp: List<&2, C.Span>) ->
    {W.after(False{}, s, i, sp) == ctx(at(False{}, s, i), cursor(False{}, s, i), sp) : S.Context}:
  match s:
    case SNil{}: {==}
    case SCon{_, _}: {==}

def same(q: Bool, +s: String, +i: U32, +sp: List<&2, C.Span>) ->
    {W.after(q, s, i, sp) == ctx(at(q, s, i), cursor(q, s, i), sp) : S.Context}:
  match q:
    case True{}: {==}
    case False{}: plain.same(s, i, sp)

def span(e: FieldEnd, +k: U32) -> C.Span:
  match e:
    case Blank{}: C.Span{k, k, False{}}
    case Plain{+i}: C.Span{i, k, False{}}
    case Quoted{+i, +esc}: C.Span{i, U32.sub(k, 1), esc}

def rows(e: FieldEnd, +k: U32, +sp: List<&2, C.Span>) -> List<&2, C.Span>:
  match e:
    case Blank{}: C.start.sp(sp, k)
    case Plain{+i}: C.Span{i, k, False{}} <> sp
    case Quoted{+i, +esc}: C.Span{i, U32.sub(k, 1), esc} <> sp

def comma(e: FieldEnd, +k: U32, +f: Nat, +t: T.Tree<U32>, +len: U32, +sp: List<&2, C.Span>, +rest: String,
    tape: R.Tape(t, len, k, SCon{Chr{44}, rest})) -> S.ReadStep(f, t, len, k, ctx(e, k, sp), 44, rest,
      S.run(f, t, len, U32.add(k, 1), S.At{C.SStart{}, U32.add(k, 1), False{}, span(e, k) <> sp})):
  match e:
    case Blank{}: S.empty.comma(f, t, len, k, sp, rest, tape)
    case Plain{+i}: S.plain.comma(f, t, len, k, i, sp, rest, tape)
    case Quoted{+i, +esc}: S.quoted.comma(f, t, len, k, i, esc, sp, rest, tape)

def cr(e: FieldEnd, +k: U32, +f: Nat, +t: T.Tree<U32>, +len: U32, +sp: List<&2, C.Span>, +rest: String,
    tape: R.Tape(t, len, k, SCon{Chr{13}, rest})) -> S.ReadStep(f, t, len, k, ctx(e, k, sp), 13, rest,
      S.run(f, t, len, U32.add(k, 1), S.At{C.SCR{}, U32.add(k, 1), False{}, rows(e, k, sp)})):
  match e:
    case Blank{}: S.empty.cr(f, t, len, k, sp, rest, tape)
    case Plain{+i}: S.plain.cr(f, t, len, k, i, sp, rest, tape)
    case Quoted{+i, +esc}: S.quoted.cr(f, t, len, k, i, esc, sp, rest, tape)

def Finished(+f: Nat, +t: T.Tree<U32>, +len: U32, +k: U32, +e: FieldEnd, +sp: List<&2, C.Span>, +rest: String) -> Data:
  +j = U32.add(U32.add(k, 1), 1)
  +Sigma<R.Tape(t, len, j, rest), _ =>
    {S.run(2n+f, t, len, k, ctx(e, k, sp)) == (T.reify(U32, t), C.SRow{rows(e, k, sp), j}) : Array<U32> & C.Scan}>

def lf.after(+e: FieldEnd, +k: U32, +f: Nat, +t: T.Tree<U32>, +len: U32, +sp: List<&2, C.Span>, +rest: String,
    +eq: {S.run(2n+f, t, len, k, ctx(e, k, sp)) == S.run(1n+f, t, len, U32.add(k, 1), S.At{C.SCR{}, U32.add(k, 1), False{}, rows(e, k, sp)}) : Array<U32> & C.Scan},
    end: S.ReadStep(f, t, len, U32.add(k, 1), S.At{C.SCR{}, U32.add(k, 1), False{}, rows(e, k, sp)}, 10, rest,
      (T.reify(U32, t), C.SRow{rows(e, k, sp), U32.add(U32.add(k, 1), 1)}))) -> Finished(f, t, len, k, e, sp, rest):
  (tape, finish, _) = end
  (tape, Equal.trans(Array<U32> & C.Scan, S.run(2n+f, t, len, k, ctx(e, k, sp)),
    S.run(1n+f, t, len, U32.add(k, 1), S.At{C.SCR{}, U32.add(k, 1), False{}, rows(e, k, sp)}),
    (T.reify(U32, t), C.SRow{rows(e, k, sp), U32.add(U32.add(k, 1), 1)}), eq, finish))

def end.after(+e: FieldEnd, +k: U32, +f: Nat, +t: T.Tree<U32>, +len: U32, +sp: List<&2, C.Span>, +rest: String,
    step: S.ReadStep(1n+f, t, len, k, ctx(e, k, sp), 13, SCon{Chr{10}, rest},
      S.run(1n+f, t, len, U32.add(k, 1), S.At{C.SCR{}, U32.add(k, 1), False{}, rows(e, k, sp)}))) -> Finished(f, t, len, k, e, sp, rest):
  (tape, eq, _) = step
  +i = U32.add(k, 1)
  lf.after(e, k, f, t, len, sp, rest, eq, S.end.lf(f, t, len, i, i, rows(e, k, sp), rest, tape))

def end(+e: FieldEnd, +k: U32, +f: Nat, +t: T.Tree<U32>, +len: U32, +sp: List<&2, C.Span>, +rest: String,
    tape: R.Tape(t, len, k, SCon{Chr{13}, SCon{Chr{10}, rest}})) -> Finished(f, t, len, k, e, sp, rest):
  end.after(e, k, f, t, len, sp, rest, cr(e, k, 1n+f, t, len, sp, SCon{Chr{10}, rest}, tape))
