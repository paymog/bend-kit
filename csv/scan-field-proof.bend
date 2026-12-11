import Base
import ./csv.bend as C
import ./scan-steps-proof.bend as S
import ./scan-reads-proof.bend as R
import ./scan-payload-proof.bend as W
import ../bytes/append-proof.bend as P
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def SameRun(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +before: S.Context, +g: Nat, +j: U32, +after: S.Context) -> Data:
  {S.run(f, t, len, i, before) == S.run(g, t, len, j, after) : Array<U32> & C.Scan}

def Consumed(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +from: S.Context, +text: String, +tail: String, +to: S.Context) -> Data:
  +Sigma<R.Tape(t, len, P.advance(String.length(text), i), tail), _ =>
    SameRun(Nat.add(String.length(text), f), t, len, i, from, f, P.advance(String.length(text), i), to)>

def at.payload(+m: W.Mode, +start: U32, +sp: List<&2, C.Span>) -> S.Context:
  S.At{W.state(m), start, W.escaped(m), sp}

def payload.result(+text: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, m: W.Mode, +start: U32, +sp: List<&2, C.Span>,
  result: W.Walked(text, tail, f, t, len, i, m, start, sp)) -> Consumed(f, t, len, i, at.payload(m, start, sp), text, tail, at.payload(m, start, sp)):
  match m:
    case W.Plain{}: result
    case W.Quoted{esc}: result

def payload(+text: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +m: W.Mode, +start: U32, +sp: List<&2, C.Span>,
  h: W.Payload(m, text), tape: R.Tape(t, len, i, text ++ tail)) -> Consumed(f, t, len, i, at.payload(m, start, sp), text, tail, at.payload(m, start, sp)):
  payload.result(text, tail, f, t, len, i, m, start, sp, W.walk(text, tail, f, t, len, i, m, start, sp, h, tape))

def one(+f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +before: S.Context, +after: S.Context, +c: U32, +tail: String,
  h: S.ReadStep(f, t, len, i, before, c, tail, S.run(f, t, len, U32.add(i, 1), after))) ->
  Consumed(f, t, len, i, before, SCon{Chr{c}, SNil{}}, tail, after):
  match h:
    case Tuple{tape, Tuple{e, u}}: (tape, e)

def join.result(+x: String, +y: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +a: S.Context, +b: S.Context, +c: S.Context,
  e: SameRun(Nat.add(String.length(x), Nat.add(String.length(y), f)), t, len, i, a, Nat.add(String.length(y), f), P.advance(String.length(x), i), b),
  r: Consumed(f, t, len, P.advance(String.length(x), i), b, y, tail, c)) -> Consumed(f, t, len, i, a, x ++ y, tail, c):
  (tape, next) = r
  +j = P.advance(String.length(x), i)
  +k = P.advance(String.length(y), j)
  +n = String.length(x)
  +m = String.length(y)
  %Equal.sym(Nat, String.length(x ++ y), Nat.add(n, m), P.length_append(x, y)) :
    +Sigma<R.Tape(t, len, P.advance(_, i), tail), _ => SameRun(Nat.add(_, f), t, len, i, a, f, P.advance(_, i), c)>
  %Equal.sym(U32, P.advance(Nat.add(n, m), i), k, P.advance_add(n, m, i)) :
    +Sigma<R.Tape(t, len, _, tail), _ => SameRun(Nat.add(Nat.add(n, m), f), t, len, i, a, f, _, c)>
  %Equal.sym(Nat, Nat.add(Nat.add(n, m), f), Nat.add(n, Nat.add(m, f)), N.add_assoc(n, m, f)) :
    +Sigma<R.Tape(t, len, k, tail), _ => SameRun(_, t, len, i, a, f, k, c)>
  (tape, Equal.trans(Array<U32> & C.Scan, S.run(Nat.add(n, Nat.add(m, f)), t, len, i, a), S.run(Nat.add(m, f), t, len, j, b), S.run(f, t, len, k, c), e, next))

def join(+x: String, +y: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +a: S.Context, +b: S.Context, +c: S.Context,
  first: Consumed(Nat.add(String.length(y), f), t, len, i, a, x, y ++ tail, b),
  second: @h:R.Tape(t, len, P.advance(String.length(x), i), y ++ tail) -> Consumed(f, t, len, P.advance(String.length(x), i), b, y, tail, c)) ->
  Consumed(f, t, len, i, a, x ++ y, tail, c):
  (tape, e) = first
  join.result(x, y, tail, f, t, len, i, a, b, c, e, second(tape))

def plain(+c: U32, +s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
  h: W.Payload(W.Plain{}, SCon{Chr{c}, s}), tape: R.Tape(t, len, i, SCon{Chr{c}, s ++ tail})) ->
  Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, SCon{Chr{c}, s}, tail, S.At{C.SUnq{}, i, False{}, sp}):
  (ok, rest) = h
  +g = Nat.add(String.length(s), f)
  +j = U32.add(i, 1)
  +a : S.Context = S.At{C.SStart{}, i, False{}, sp}
  +b : S.Context = S.At{C.SUnq{}, i, False{}, sp}
  join(SCon{Chr{c}, SNil{}}, s, tail, f, t, len, i, a, b, b,
    one(g, t, len, i, a, b, c, s ++ tail, S.start.plain(g, t, len, i, sp, c, s ++ tail, W.ordinary.eq(C.byte.kind(c), ok), tape)),
    next => payload(s, tail, f, t, len, j, W.Plain{}, i, sp, rest, next))
