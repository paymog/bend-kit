import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-budget-proof.bend as Budget
import ./closure-sound-proof.bend as Sound
import ./closure-reach-proof.bend as In
import ./dfa-lead-closure-proof.bend as Cover
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F

def prev(at: P.At) -> Maybe<&2, Char>:
  P.At{_, old, _} = at
  old

def remaining(at: P.At) -> String:
  P.At{_, _, s} = at
  s

def Caps() -> Data:
  List<&2, Maybe<&2, U32>>

def none(+q: U32, member: Cover.In(q, Nil{})) -> Empty:
  Budget.impossible(Equal.sym(Bool, False{}, True{}, member))

def singleton(+p: U32, +q: U32, side: {p == q : U32} | Cover.In(q, Nil{})) -> {p == q : U32}:
  match side:
    case Inl{eq}:
      eq
    case Inr{nope}:
      Empty.absurd({p == q : U32}, none(q, nope))

def only(+p: U32, +q: U32, member: Cover.In(q, [p])) -> {p == q : U32}:
  singleton(p, q, In.split(U32.is_eq(p, q), p, q, Nil{}, {==}, member))

def append(ms: List<&2, F.Move>, +ns: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point, +dst: F.Point,
    left: F.Trace(ms, prog, src, mid), right: F.Trace(ns, prog, mid, dst)) -> F.Trace(List.append(&2, F.Move, ms, ns), prog, src, dst):
  match ms:
    case Nil{}:
      %Equal.sym(F.Point, src, mid, left) : F.Trace(ns, prog, _, dst)
      right
    case Con{+m, t}:
      (step, rest) = left
      (step, append(t, ns, prog, F.next(m, src), mid, dst, rest, right))

def Edge(+prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +q: U32, +caps: Caps()) -> Data:
  +Sigma<F.Move, m => +Sigma<Caps(), cs => +Sigma<F.Step(m, prog, F.Point{at, p, caps}), _ =>
    {F.next(m, F.Point{at, p, caps}) == F.Point{at, q, cs} : F.Point}>>>

def branch(+prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +q: U32, +caps: Caps(), +i: R.Inst, +order: F.Branch, +k: U32,
    lookup: {R.trie.at(R.Inst, prog, p) == Some{i} : Maybe<&2, R.Inst>}, direction: {F.branch(i, order) == Some{k} : Maybe<&2, U32>},
    ends: {k == q : U32}) -> Edge(prog, at, p, q, caps):
  (F.Branch{i, order, k}, (caps, ((lookup, direction), (%ends : {F.Point{at, k, caps} == F.Point{at, _, caps} : F.Point}; {==}))))

def split(+prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +q: U32, +caps: Caps(), +x: U32, +y: U32,
    lookup: {R.trie.at(R.Inst, prog, p) == Some{R.ISplit{x, y}} : Maybe<&2, R.Inst>}, side: {x == q : U32} | Cover.In(q, [y])) -> Edge(prog, at, p, q, caps):
  match side:
    case Inl{eq}:
      branch(prog, at, p, q, caps, R.ISplit{x, y}, F.Primary{}, x, lookup, {==}, eq)
    case Inr{second}:
      branch(prog, at, p, q, caps, R.ISplit{x, y}, F.Secondary{}, y, lookup, {==}, only(y, q, second))

def test(on: Bool, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +p: U32, +q: U32, +caps: Caps(), +k: U32,
    lookup: {R.trie.at(R.Inst, prog, p) == Some{R.IAssert{k}} : Maybe<&2, R.Inst>}, ok: {R.assert.ok(k, prev, String.get(s, 0n)) == on : Bool},
    found: Cover.In(q, G.assertions(on, p))) -> Edge(prog, P.At{pos, prev, s}, p, q, caps):
  match on:
    case True{}:
      +at : P.At = P.At{pos, prev, s}
      +next = (p + 1 : U32)
      (F.Assert{k}, (caps, ((lookup, ok), (%only(next, q, found) : {F.Point{at, next, caps} == F.Point{at, _, caps} : F.Point}; {==}))))
    case False{}:
      Empty.absurd(Edge(prog, P.At{pos, prev, s}, p, q, caps), none(q, found))

def edge(op: Maybe<&2, R.Inst>, +prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +q: U32, +caps: Caps(),
    lookup: {R.trie.at(R.Inst, prog, p) == op : Maybe<&2, R.Inst>},
    found: Cover.In(q, G.edges(op, p, prev(at), String.get(remaining(at), 0n)))) -> Edge(prog, at, p, q, caps):
  match op at:
    case Some{R.IJmp{+x}} +cursor:
      branch(prog, cursor, p, q, caps, R.IJmp{x}, F.Primary{}, x, lookup, {==}, only(x, q, found))
    case Some{R.ISplit{+x, +y}} +cursor:
      split(prog, cursor, p, q, caps, x, y, lookup, In.split(U32.is_eq(x, q), x, q, [y], {==}, found))
    case Some{R.ISave{+k}} P.At{+pos, +prior, +s}:
      +cursor : P.At = P.At{pos, prior, s}
      +saved = List.set(&2, Maybe<&2, U32>, caps, U32.to_nat(k), Some{pos})
      +next = (p + 1 : U32)
      (F.Save{k}, (saved, (lookup, (%only(next, q, found) : {F.Point{cursor, next, saved} == F.Point{cursor, _, saved} : F.Point}; {==}))))
    case Some{R.IAssert{+k}} P.At{+pos, +prior, +s}:
      test(R.assert.ok(k, prior, String.get(s, 0n)), prog, pos, prior, s, p, q, caps, k, lookup, {==}, found)
    case Some{R.ISet{_, _}} +cursor:
      Empty.absurd(Edge(prog, cursor, p, q, caps), none(q, found))
    case Some{R.IMatch{}} +cursor:
      Empty.absurd(Edge(prog, cursor, p, q, caps), none(q, found))
    case None{} +cursor:
      Empty.absurd(Edge(prog, cursor, p, q, caps), none(q, found))

def Epsilon(+prog: R.Trie<R.Inst>, +at: P.At, +p: U32, +q: U32, +caps: Caps()) -> Data:
  +Sigma<List<&2, F.Move>, ms => +Sigma<Caps(), cs => F.Trace(ms, prog, F.Point{at, p, caps}, F.Point{at, q, cs})>>

def advance(+prog: R.Trie<R.Inst>, +at: P.At, +start: U32, +p: U32, +q: U32, +init: Caps(), +caps: Caps(), +ms: List<&2, F.Move>,
    prefix: F.Trace(ms, prog, F.Point{at, start, init}, F.Point{at, p, caps}), move: Edge(prog, at, p, q, caps)) -> Epsilon(prog, at, start, q, init):
  (+m, (+cs, (valid, same))) = move
  +dst : F.Point = F.Point{at, q, cs}
  +mid : F.Point = F.Point{at, p, caps}
  (List.append(&2, F.Move, ms, [m]), (cs, append(ms, [m], prog, F.Point{at, start, init}, mid, dst, prefix, (valid, same))))

def hop(+prog: R.Trie<R.Inst>, +at: P.At, +start: U32, +p: U32, +q: U32, +init: Caps(), prefix: Epsilon(prog, at, start, p, init),
    live: Cover.In(q, G.succ(G.Graph{prog, prev(at), String.get(remaining(at), 0n)}, p))) -> Epsilon(prog, at, start, q, init):
  (+ms, (+caps, trace)) = prefix
  advance(prog, at, start, p, q, init, caps, ms, trace, edge(R.trie.at(R.Inst, prog, p), prog, at, p, q, caps, {==}, live))

def trace(route: Sound.Route, +prog: R.Trie<R.Inst>, +at: P.At, +start: U32, +q: U32, +init: Caps(),
    path: Sound.Path(route, G.Graph{prog, prev(at), String.get(remaining(at), 0n)}, [start], q)) -> Epsilon(prog, at, start, q, init):
  match route:
    case Sound.Root{}:
      (Nil{}, (init, Equal.cong(U32, F.Point, p => F.Point{at, p, init}, start, q, only(start, q, path))))
    case Sound.Hop{+p, prior}:
      (pre, step) = path
      hop(prog, at, start, p, q, init, trace(prior, prog, at, start, p, init, pre), step)
