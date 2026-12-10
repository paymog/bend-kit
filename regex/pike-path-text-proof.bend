import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./ast-match-model.bend as D

def text(ms: List<&2, F.Move>) -> String:
  match ms:
    case Nil{}:
      SNil{}
    case Con{F.Char{c, _, _}, t}:
      SCon{Chr{c}, text(t)}
    case Con{F.Branch{_, _, _}, t}:
      text(t)
    case Con{F.Save{_}, t}:
      text(t)
    case Con{F.Assert{_}, t}:
      text(t)

def rest(pt: F.Point) -> String:
  F.Point{P.At{_, _, s}, _, _} = pt
  s

def prev(pt: F.Point) -> Maybe<&2, Char>:
  F.Point{P.At{_, p, _}, _, _} = pt
  p

def HasText(+taken: String, +src: F.Point, +dest: F.Point) -> Data:
  +Sigma<{rest(src) == taken ++ rest(dest) : String}, _ => {prev(dest) == D.prior(taken, prev(src)) : Maybe<&2, Char>}>

def allowed(c: Maybe<&2, Char>) -> Data:
  match c:
    case None{}:
      Empty
    case Some{_}:
      Unit

def unbox(c: Maybe<&2, Char>) -> Char:
  match c:
    case None{}:
      Chr{0}
    case Some{x}:
      x

def char.text(s: String, +c: U32, +taken: String, +suffix: String,
    head: {String.get(s, 0n) == Some{Chr{c}} : Maybe<&2, Char>}, tail: {F.tail(s) == taken ++ suffix : String}) ->
    {s == SCon{Chr{c}, taken ++ suffix} : String}:
  match s:
    case SNil{}:
      Empty.absurd({SNil{} == SCon{Chr{c}, taken ++ suffix} : String}, (%Equal.sym(Maybe<&2, Char>, None{}, Some{Chr{c}}, head) : allowed(_); Unit{}))
    case SCon{+x, +t}:
      +same = Equal.cong(Maybe<&2, Char>, Char, unbox, Some{x}, Some{Chr{c}}, head)
      %same : {SCon{x, t} == SCon{_, taken ++ suffix} : String}
      Equal.cong(String, String, tail => SCon{x, tail}, t, taken ++ suffix, tail)

def prepend(m: F.Move, +prog: R.Trie<R.Inst>, src: F.Point, +dest: F.Point, +ms: List<&2, F.Move>,
    evidence: F.Step(m, prog, src), later: HasText(text(ms), F.next(m, src), dest)) -> HasText(text(m <> ms), src, dest):
  match m src:
    case F.Branch{_, _, _} F.Point{P.At{_, _, _}, _, _}:
      later
    case F.Save{_} F.Point{P.At{_, _, _}, _, _}:
      later
    case F.Assert{_} F.Point{P.At{_, _, _}, _, _}:
      later
    case F.Char{+c, _, _} F.Point{P.At{_, _, s}, _, _}:
      (_, (head, _)) = evidence
      (tail, previous) = later
      (char.text(s, c, text(ms), rest(dest), head, tail), previous)

def exact(moves: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +dest: F.Point, trace: F.Trace(moves, prog, src, dest)) ->
    HasText(text(moves), src, dest):
  match moves:
    case Nil{}:
      %trace : HasText(SNil{}, src, _)
      ({==}, {==})
    case Con{+m, +t}:
      (op, later) = trace
      prepend(m, prog, src, dest, t, op, exact(t, prog, F.next(m, src), dest, later))
