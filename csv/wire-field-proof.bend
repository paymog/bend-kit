import Base
import ./csv.bend as C
import ./needs-proof.bend as Needs
import ./quote-chunks-proof.bend as Q
import ./roundtrip-model.bend as M
import ./scan-field-proof.bend as F
import ./scan-payload-proof.bend as W
import ./scan-quoted-proof.bend as Quote
import ./scan-reads-proof.bend as R
import ./scan-steps-proof.bend as S
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T

def text(quoted: Bool, +s: String) -> String:
  match quoted:
    case False{}: s
    case True{}: SCon{Chr{34}, Quote.inner(M.chunks(s)) ++ "\""}

def quoted.tail(+xs: List<&2, String>, +tail: String) ->
    {M.join("\"\"", xs, "\"" ++ tail) == (M.join("\"\"", xs, SNil{}) ++ "\"") ++ tail : String}:
  +raw = M.join("\"\"", xs, SNil{})
  Equal.trans(String, M.join("\"\"", xs, "\"" ++ tail), raw ++ ("\"" ++ tail), (raw ++ "\"") ++ tail,
    Q.append("\"\"", xs, "\"" ++ tail), Equal.sym(String, (raw ++ "\"") ++ tail, raw ++ ("\"" ++ tail), Packed.append_assoc(raw, "\"", tail)))

def append(quoted: Bool, +s: String, +tail: String) -> {M.field.pick(quoted, s, tail) == text(quoted, s) ++ tail : String}:
  match quoted:
    case False{}: {==}
    case True{}:
      +xs = M.chunks(s)
      Equal.cong(String, String, a => SCon{Chr{34}, a}, M.join("\"\"", xs, "\"" ++ tail), (Quote.inner(xs) ++ "\"") ++ tail, quoted.tail(xs, tail))

def plain.context(s: String, +i: U32, +sp: List<&2, C.Span>) -> S.Context:
  match s:
    case SNil{}: S.At{C.SStart{}, i, False{}, sp}
    case SCon{_, _}: S.At{C.SUnq{}, i, False{}, sp}

def after(quoted: Bool, +s: String, +i: U32, +sp: List<&2, C.Span>) -> S.Context:
  match quoted:
    case True{}: S.At{C.SQQ{}, U32.add(i, 1), Quote.end.esc(False{}, Quote.xs.tail(M.chunks(s))), sp}
    case False{}: plain.context(s, i, sp)

def Allowed(quoted: Bool, +s: String) -> Data:
  match quoted:
    case True{}: Unit
    case False{}: {Needs.needs(s) == False{} : Bool}

def selected(quoted: Bool, +s: String, equal: {Needs.needs(s) == quoted : Bool}) -> Allowed(quoted, s):
  match quoted:
    case True{}: Unit{}
    case False{}: equal

def scan.plain(+s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    ok: {Needs.needs(s) == False{} : Bool}, tape: R.Tape(t, len, i, s ++ tail)) ->
    F.Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, s, tail, plain.context(s, i, sp)):
  match s:
    case SNil{}: (tape, {==})
    case SCon{Chr{+c}, +rest}: F.plain(c, rest, tail, f, t, len, i, sp, W.plain(s, ok), tape)

def scan(quoted: Bool, +s: String, +tail: String, +f: Nat, +t: T.Tree<U32>, +len: U32, +i: U32, +sp: List<&2, C.Span>,
    ok: Allowed(quoted, s), tape: R.Tape(t, len, i, text(quoted, s) ++ tail)) ->
    F.Consumed(f, t, len, i, S.At{C.SStart{}, i, False{}, sp}, text(quoted, s), tail, after(quoted, s, i, sp)):
  match quoted:
    case False{}: scan.plain(s, tail, f, t, len, i, sp, ok, tape)
    case True{}: Quote.wrap(M.chunks(s), tail, f, t, len, i, sp, Q.plain(s), tape)
