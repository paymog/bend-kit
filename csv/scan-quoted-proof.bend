import Base
import ./csv.bend as C
import ./roundtrip-model.bend as M
import ./quote-chunks-proof.bend as Q
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ./scan-payload-proof.bend as W
import ./scan-field-proof.bend as F
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T

def end.esc(+esc: Bool, chunks: List<&2, String>) -> Bool:
  match chunks:
    case Nil{}: esc
    case Con{x, t}: True{}

def end.true(chunks: List<&2, String>) -> {end.esc(True{}, chunks) == True{} : Bool}:
  match chunks:
    case Nil{}: {==}
    case Con{x, t}: {==}

def inner(+chunks: List<&2, String>) -> String:
  M.join("\"\"", chunks, SNil{})

def at(+start: U32, +esc: Bool, +sp: List<&2, C.Span>) -> S.Context:
  F.at.payload(W.Quoted{esc}, start, sp)

def pair(+tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2,C.Span>,
  h: R.Tape(t, len, i, SCon{Chr{34}, SCon{Chr{34}, tail}})) -> F.Consumed(f, t, len, i, at(start, esc, sp), "\"\"", tail, at(start, True{}, sp)):
  +a = at(start, esc, sp)
  +b : S.Context = S.At{C.SQQ{}, start, esc, sp}
  +c = at(start, True{}, sp)
  +j = U32.add(i, 1)
  F.join("\"", "\"", tail, f, t, len, i, a, b, c,
    F.one(1n+f, t, len, i, a, b, 34, SCon{Chr{34}, tail}, S.quote(1n+f, t, len, i, start, esc, sp, SCon{Chr{34}, tail}, h)),
    h2 => F.one(f, t, len, j, b, c, 34, tail, S.doubled(f, t, len, j, start, esc, sp, tail, h2)))

def xs.tail(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, t}: t

def Walked(+xs: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>) -> Data:
  F.Consumed(f, t, len, i, at(start, esc, sp), inner(xs), tail, at(start, end.esc(esc, xs.tail(xs)), sp))

def pair.tail(+xs: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>,
  h: R.Tape(t, len, i, "\"\"" ++ (inner(xs) ++ tail)),
  go: @tape:R.Tape(t, len, U32.add(U32.add(i, 1), 1), inner(xs) ++ tail) -> Walked(xs, tail, f, t, len, U32.add(U32.add(i, 1), 1), start, True{}, sp)) ->
  F.Consumed(f, t, len, i, at(start, esc, sp), "\"\"" ++ inner(xs), tail, at(start, True{}, sp)):
  %end.true(xs.tail(xs)) :
    F.Consumed(f, t, len, i, at(start, esc, sp), "\"\"" ++ inner(xs), tail, at(start, _, sp))
  F.join("\"\"", inner(xs), tail, f, t, len, i, at(start, esc, sp), at(start, True{}, sp), at(start, end.esc(True{}, xs.tail(xs)), sp),
    pair(inner(xs) ++ tail, Nat.add(String.length(inner(xs)), f), t, len, i, start, esc, sp, h), go)

def chunk(+x: String, +y: String, +rest: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>,
  h: Q.NoQuote(x), tape: R.Tape(t, len, i, inner(x <> y <> rest) ++ tail),
  go: @h:R.Tape(t, len, U32.add(U32.add(P.advance(String.length(x), i), 1), 1), inner(y <> rest) ++ tail) ->
    Walked(y <> rest, tail, f, t, len, U32.add(U32.add(P.advance(String.length(x), i), 1), 1), start, True{}, sp)) ->
  Walked(x <> y <> rest, tail, f, t, len, i, start, esc, sp):
  +sep = "\"\"" ++ inner(y <> rest)
  +j = P.advance(String.length(x), i)
  +g = Nat.add(String.length(sep), f)
  F.join(x, sep, tail, f, t, len, i, at(start, esc, sp), at(start, esc, sp), at(start, True{}, sp),
    F.payload(x, sep ++ tail, g, t, len, i, W.Quoted{esc}, start, sp, W.quoted(x, esc, h),
      (%P.append_assoc(x, sep, tail) : R.Tape(t, len, i, _); tape)),
    h2 => pair.tail(y <> rest, tail, f, t, len, j, start, esc, sp, h2, go))

def last(+x: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>,
  h: Q.NoQuote(x), tape: R.Tape(t, len, i, (x ++ SNil{}) ++ tail)) -> Walked([x], tail, f, t, len, i, start, esc, sp):
  %Equal.sym(String, x ++ SNil{}, x, P.append_nil(x)) : F.Consumed(f, t, len, i, at(start, esc, sp), _, tail, at(start, esc, sp))
  F.payload(x, tail, f, t, len, i, W.Quoted{esc}, start, sp, W.quoted(x, esc, h), (%P.append_nil(x) : R.Tape(t, len, i, _ ++ tail); tape))

def walk(+xs: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +esc: Bool, +sp: List<&2, C.Span>,
  h: Q.AllPlain(xs), tape: R.Tape(t, len, i, inner(xs) ++ tail)) -> Walked(xs, tail, f, t, len, i, start, esc, sp):
  match xs:
    case Nil{}: (tape, {==})
    case Con{+x, Nil{}}:
      (head, end) = h
      last(x, tail, f, t, len, i, start, esc, sp, head, tape)
    case Con{+x, Con{+y, +rest}}:
      (head, other) = h
      chunk(x, y, rest, tail, f, t, len, i, start, esc, sp, head, tape,
        h2 => walk(y <> rest, tail, f, t, len, U32.add(U32.add(P.advance(String.length(x), i), 1), 1), start, True{}, sp, other, h2))

def closing(+xs: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +start: U32, +sp: List<&2,C.Span>,
  h: Q.AllPlain(xs), tape: R.Tape(t, len, i, (inner(xs) ++ "\"") ++ tail)) ->
  F.Consumed(f, t, len, i, at(start, False{}, sp), inner(xs) ++ "\"", tail, S.At{C.SQQ{}, start, end.esc(False{}, xs.tail(xs)), sp}):
  +esc = end.esc(False{}, xs.tail(xs))
  +j = P.advance(String.length(inner(xs)), i)
  +a = at(start, False{}, sp)
  +b = at(start, esc, sp)
  +c : S.Context = S.At{C.SQQ{}, start, esc, sp}
  +suffix : String = SCon{Chr{34}, tail}
  F.join(inner(xs), "\"", tail, f, t, len, i, a, b, c,
    walk(xs, suffix, 1n+f, t, len, i, start, False{}, sp, h,
      (%P.append_assoc(inner(xs), "\"", tail) : R.Tape(t, len, i, _); tape)),
    next => F.one(f, t, len, j, b, c, 34, tail, S.quote(f, t, len, j, start, esc, sp, tail, next)))

def wrap(+xs: List<&2, String>, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2,C.Span>,
  h: Q.AllPlain(xs), tape: R.Tape(t, len, i, SCon{Chr{34}, (inner(xs) ++ "\"") ++ tail})) ->
  F.Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, SCon{Chr{34}, inner(xs) ++ "\""}, tail,
    S.At{C.SQQ{}, U32.add(i, 1), end.esc(False{}, xs.tail(xs)), sp}):
  +insides = inner(xs) ++ "\""
  +j = U32.add(i, 1)
  +g = Nat.add(String.length(insides), f)
  +a : S.Context = S.At{C.SStart{}, i, False{}, sp}
  +b = at(j, False{}, sp)
  +c : S.Context = S.At{C.SQQ{}, j, end.esc(False{}, xs.tail(xs)), sp}
  F.join("\"", insides, tail, f, t, len, i, a, b, c,
    F.one(g, t, len, i, a, b, 34, insides ++ tail, S.open.quote(g, t, len, i, sp, insides ++ tail, tape)),
    next => closing(xs, tail, f, t, len, j, j, sp, h, next))
