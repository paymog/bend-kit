import Base
import ./csv.bend as C
import ./encode-rows-proof.bend as Input
import ./field-delimiter-proof.bend as D
import ./field-placement-proof.bend as Position
import ./needs-proof.bend as Needs
import ./quote-octets-proof.bend as Oct
import ./roundtrip-model.bend as M
import ./row-cut-proof.bend as Cut
import ./row-place-proof.bend as Place
import ./row-scan-proof.bend as Row
import ./scan-reads-proof.bend as R
import ./wire-field-proof.bend as W
import ./wire-field-step-proof.bend as Step
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def remaining(+s: String, +ss: List<&2, String>, +tail: String) -> String:
  M.field(s, M.fields.more(ss, "\r\n" ++ tail))

def final.sp(+q: Bool, +s: String, +i: U32, +sp: List<&2, C.Span>) -> Data:
  +e = D.at(q, s, i)
  +k = D.cursor(q, s, i)
  {D.rows(e, k, sp) == D.span(e, k) <> sp : List<&2, C.Span>}

def previous.plain(s: String, +i: U32, +p: C.Span, +sp: List<&2, C.Span>) -> final.sp(False{}, s, i, p <> sp):
  match s:
    case SNil{}: {==}
    case SCon{_, _}: {==}

def previous(q: Bool, +s: String, +i: U32, +p: C.Span, +sp: List<&2, C.Span>) -> final.sp(q, s, i, p <> sp):
  match q:
    case False{}: previous.plain(s, i, p, sp)
    case True{}: {==}

def Last(+q: Bool, +s: String, rest: List<&2, String>, +i: U32, +sp: List<&2, C.Span>) -> Data:
  match rest:
    case Nil{}: final.sp(q, s, i, sp)
    case Con{_, _}: Unit

def last.previous(+s: String, rest: List<&2, String>, +i: U32, +p: C.Span, +sp: List<&2, C.Span>) -> Last(Needs.needs(s), s, rest, i, p <> sp):
  match rest:
    case Nil{}: previous(Needs.needs(s), s, i, p, sp)
    case Con{_, _}: Unit{}

def close(+q: Bool, +s: String, +source: String, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s),
    +eq: {source == W.text(q, s) ++ ("\r\n" ++ tail) : String}, end: final.sp(q, s, i, sp),
    ok: W.Allowed(q, s), hist: Cut.Layout(len, t, sp, rev),
    place: Place.Place(len, t, lim, i, pre, source), tape: R.Tape(t, len, i, source)) ->
    Row.Scanned(len, t, lim, i, sp, source, tail, s <> rev):
  +w = W.text(q, s) ++ ("\r\n" ++ tail)
  %Equal.sym(String, source, w, eq) : Row.Scanned(len, t, lim, i, sp, _, tail, s <> rev)
  Row.finish(q, s, tail, pre, len, t, lim, i, sp, rev, hu, oct, Place.rewrite(len, t, lim, i, pre, source, w, eq, place), end, hist,
    Step.line(q, s, tail, 1n+String.length(tail), t, len, i, sp, ok, (%eq : R.Tape(t, len, i, _); tape)))

def CommaTail(+s: String, +source: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +out: List<&2, String>, +tail: String) -> Type:
  +q = Needs.needs(s)
  +w = W.text(q, s)
  +k = D.cursor(q, s, i)
  +p = D.span(D.at(q, s, i), k)
  +j = U32.add(k, 1)
  Place.Place(len, t, lim, j, (pre ++ w) ++ ",", source) -> R.Tape(t, len, j, source) ->
    Cut.Layout(len, t, p <> sp, s <> rev) -> Row.Scanned(len, t, lim, j, p <> sp, source, tail, out)

def more.after(+s: String, +source: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +out: List<&2, String>, +tail: String, +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s),
    +place: Place.Place(len, t, lim, i, pre, W.text(Needs.needs(s), s) ++ SCon{Chr{44}, source}),
    hist: Cut.Layout(len, t, sp, rev), first: Step.Comma(Needs.needs(s), s, source, 1n+String.length(source), t, len, i, sp),
    next: CommaTail(s, source, pre, len, t, lim, i, sp, rev, out, tail)) ->
    Row.Scanned(len, t, lim, i, sp, W.text(Needs.needs(s), s) ++ SCon{Chr{44}, source}, tail, out):
  (tape, eq) = first
  +q = Needs.needs(s)
  +w = W.text(q, s)
  +k = D.cursor(q, s, i)
  +p = D.span(D.at(q, s, i), k)
  Row.pass(q, s, source, tail, len, t, lim, i, sp, out, eq,
    next(Place.move(k, len, t, pre ++ w, ",", source, lim, hu, Place.move(i, len, t, pre, w, SCon{Chr{44}, source}, lim, hu, place)),
      tape, Cut.push(len, t, p, s, sp, rev, hist, Position.field(q, s, pre, SCon{Chr{44}, source}, i, len, t, lim, hu, oct, place))))

def more(+s: String, +source: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +out: List<&2, String>, +tail: String, +hu: N.le(lim, L.pow2(32n)), +oct: Oct.Octets(s),
    place: Place.Place(len, t, lim, i, pre, M.field(s, SCon{Chr{44}, source})), tape: R.Tape(t, len, i, M.field(s, SCon{Chr{44}, source})),
    hist: Cut.Layout(len, t, sp, rev), next: CommaTail(s, source, pre, len, t, lim, i, sp, rev, out, tail)) ->
    Row.Scanned(len, t, lim, i, sp, M.field(s, SCon{Chr{44}, source}), tail, out):
  +q = Needs.needs(s)
  +p = M.field(s, SCon{Chr{44}, source})
  +w = W.text(q, s) ++ SCon{Chr{44}, source}
  +eq = W.append(q, s, SCon{Chr{44}, source})
  %Equal.sym(String, p, w, eq) : Row.Scanned(len, t, lim, i, sp, _, tail, out)
  more.after(s, source, pre, len, t, lim, i, sp, rev, out, tail, hu, oct,
    Place.rewrite(len, t, lim, i, pre, p, w, eq, place), hist,
    Step.comma(q, s, source, 1n+String.length(source), t, len, i, sp, W.selected(q, s, {==}), (%eq : R.Tape(t, len, i, _); tape)), next)

def walk.next(+s: String, +y: String, +ys: List<&2, String>, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +hu: N.le(lim, L.pow2(32n)),
    oct: Oct.Octets(s), hist: Cut.Layout(len, t, sp, rev),
    place: Place.Place(len, t, lim, i, pre, remaining(s, y <> ys, tail)), tape: R.Tape(t, len, i, remaining(s, y <> ys, tail)),
    rec: CommaTail(s, remaining(y, ys, tail), pre, len, t, lim, i, sp, rev, List.reverse.go(&2, String, y <> ys, s <> rev), tail)) ->
    Row.Scanned(len, t, lim, i, sp, remaining(s, y <> ys, tail), tail, List.reverse.go(&2, String, s <> y <> ys, rev)):
  more(s, remaining(y, ys, tail), pre, len, t, lim, i, sp, rev, List.reverse.go(&2, String, y <> ys, s <> rev), tail, hu, oct, place, tape, hist, rec)

def walk(+s: String, +rest: List<&2, String>, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +sp: List<&2, C.Span>, +rev: List<&2, String>, +hu: N.le(lim, L.pow2(32n)),
    cs: Input.Fields(lim, s <> rest), last: Last(Needs.needs(s), s, rest, i, sp), hist: Cut.Layout(len, t, sp, rev),
    place: Place.Place(len, t, lim, i, pre, remaining(s, rest, tail)), tape: R.Tape(t, len, i, remaining(s, rest, tail))) ->
    Row.Scanned(len, t, lim, i, sp, remaining(s, rest, tail), tail, List.reverse.go(&2, String, s <> rest, rev)):
  match rest:
    case Nil{}:
      (oct, _, _) = cs
      +q = Needs.needs(s)
      close(q, s, remaining(s, Nil{}, tail), tail, pre, len, t, lim, i, sp, rev, hu, oct, W.append(q, s, "\r\n" ++ tail), last, W.selected(q, s, {==}), hist, place, tape)
    case Con{+y, +ys}:
      (oct, _, next) = cs
      +q = Needs.needs(s)
      +w = W.text(q, s)
      +k = D.cursor(q, s, i)
      +j = U32.add(k, 1)
      +p = D.span(D.at(q, s, i), k)
      +next_row : CommaTail(s, remaining(y, ys, tail), pre, len, t, lim, i, sp, rev, List.reverse.go(&2, String, y <> ys, s <> rev), tail) =
        at => bytes => cuts => walk(y, ys, tail, (pre ++ w) ++ ",", len, t, lim, j, p <> sp, s <> rev, hu, next, last.previous(y, ys, j, p, sp), cuts, at, bytes)
      walk.next(s, y, ys, tail, pre, len, t, lim, i, sp, rev, hu, oct, hist, place, tape, next_row)

def active.last(q: Bool, +c: U32, +rest: String, +i: U32) -> final.sp(q, SCon{Chr{c}, rest}, i, Nil{}):
  match q:
    case False{}: {==}
    case True{}: {==}

def singleton(+s: String, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +hu: N.le(lim, L.pow2(32n)), cs: Input.Fields(lim, [s]),
    place: Place.Place(len, t, lim, i, pre, M.fields([s], "\r\n" ++ tail)), tape: R.Tape(t, len, i, M.fields([s], "\r\n" ++ tail))) ->
    Row.Scanned(len, t, lim, i, Nil{}, M.fields([s], "\r\n" ++ tail), tail, [s]):
  match s:
    case SNil{}: close(True{}, SNil{}, "\"\"" ++ ("\r\n" ++ tail), tail, pre, len, t, lim, i, Nil{}, Nil{}, hu, {==}, {==}, {==}, Unit{}, Unit{}, place, tape)
    case SCon{Chr{+c}, +rest}:
      (oct, _, _) = cs
      +x : String = SCon{Chr{c}, rest}
      +q = Needs.needs(x)
      close(q, x, M.fields([x], "\r\n" ++ tail), tail, pre, len, t, lim, i, Nil{}, Nil{}, hu, oct,
        W.append(q, x, "\r\n" ++ tail), active.last(q, c, rest, i), W.selected(q, x, {==}), Unit{}, place, tape)

def empty.after(+tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +hu: N.le(lim, L.pow2(32n)), place: Place.Place(len, t, lim, i, pre, "\r\n" ++ tail),
    got: D.Finished(1n+String.length(tail), t, len, i, D.Blank{}, Nil{}, tail)) ->
    Row.Scanned(len, t, lim, i, Nil{}, "\r\n" ++ tail, tail, Nil{}):
  (tape, eq) = got
  (U32.add(U32.add(i, 1), 1), pre ++ "\r\n", Nil{}, Place.move(i, len, t, pre, "\r\n", tail, lim, hu, place), tape, Unit{}, eq)

def scan(+ss: List<&2, String>, +tail: String, +pre: String, +len: U32, +t: T.Tree<U32>, +lim: Nat, +i: U32,
    +hu: N.le(lim, L.pow2(32n)), cs: Input.Fields(lim, ss),
    place: Place.Place(len, t, lim, i, pre, M.fields(ss, "\r\n" ++ tail)), tape: R.Tape(t, len, i, M.fields(ss, "\r\n" ++ tail))) ->
    Row.Scanned(len, t, lim, i, Nil{}, M.fields(ss, "\r\n" ++ tail), tail, List.reverse(&2, String, ss)):
  match ss:
    case Nil{}: empty.after(tail, pre, len, t, lim, i, hu, place, D.end(D.Blank{}, i, 1n+String.length(tail), t, len, Nil{}, tail, tape))
    case Con{+x, Nil{}}: singleton(x, tail, pre, len, t, lim, i, hu, cs, place, tape)
    case Con{+x, Con{+y, +ys}}:
      +d = "\r\n" ++ tail
      +src = M.fields(x <> y <> ys, d)
      +new = remaining(x, y <> ys, tail)
      +eq = M.fields.many(x, y, ys, d)
      %Equal.sym(String, src, new, eq) : Row.Scanned(len, t, lim, i, Nil{}, _, tail, List.reverse(&2, String, x <> y <> ys))
      walk(x, y <> ys, tail, pre, len, t, lim, i, Nil{}, Nil{}, hu, cs, Unit{}, Unit{},
        Place.rewrite(len, t, lim, i, pre, src, new, eq, place), (%eq : R.Tape(t, len, i, _); tape))
