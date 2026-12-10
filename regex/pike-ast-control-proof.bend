import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-ast-leaf-proof.bend as Leaf
import ./ast-match-model.bend as D
import ./pike-path-decode-proof.bend as Decode
import ./pike-move-invert-proof.bend as Invert
import bend-mathlib@0.8.0.0/nat.bend as N

def cursor(pt: F.Point) -> P.At:
  F.Point{at, _, _} = pt
  at

def cursor.rest(at: P.At) -> String:
  P.At{_, _, rest} = at
  rest

def cursor.prev(at: P.At) -> Maybe<&2, Char>:
  P.At{_, prev, _} = at
  prev

def Across(+n: R.Node, +s: String, +a: P.At, +b: P.At) -> Data:
  +Sigma<+Sigma<{cursor.rest(a) == s ++ cursor.rest(b) : String}, _ =>
    {cursor.prev(b) == D.prior(s, cursor.prev(a)) : Maybe<&2, Char>}>, _ =>
      +Sigma<Nat, f => D.Accepts(f, n, s, cursor.prev(a), cursor.rest(b))>>

def reframe(+n: R.Node, +src: F.Point, +dst: F.Point, +a: F.Point, +b: F.Point, +s: String,
    start: {cursor(a) == cursor(src) : P.At}, stop: {cursor(b) == cursor(dst) : P.At},
    accept: Leaf.Derives(n, a, b, s)) -> Leaf.Derives(n, src, dst, s):
  F.Point{P.At{+si, +sp, +ss}, _, _} = src
  F.Point{P.At{+ti, +tp, +ts}, _, _} = dst
  F.Point{P.At{+ai, +ap, +as}, _, _} = a
  F.Point{P.At{+bi, +bp, +bs}, _, _} = b
  %start : Across(n, s, _, P.At{ti, tp, ts})
  %stop : Across(n, s, P.At{ai, ap, as}, _)
  accept

def quiet.save(+k: U32, pt: F.Point) -> {cursor(F.next(F.Save{k}, pt)) == cursor(pt) : P.At}:
  F.Point{P.At{_, _, _}, _, _} = pt
  {==}

def quiet.branch(+op: R.Inst, +side: F.Branch, +dest: U32, pt: F.Point) ->
    {cursor(F.next(F.Branch{op, side, dest}, pt)) == cursor(pt) : P.At}:
  F.Point{_, _, _} = pt
  {==}

# A control instruction changes the PC and possibly captures, but consumes no
# input. At least one trace move is removed even when a repeat body was empty.
def Go(+ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +q: U32, +end: F.Point) -> Data:
  +Sigma<F.Point, dst => +Sigma<{Decode.pc(dst) == q : U32}, _ =>
    +Sigma<{cursor(dst) == cursor(src) : P.At}, _ =>
      +Sigma<List<&2, F.Move>, rest => +Sigma<N.lt(Leaf.count(rest), Leaf.count(ms)), _ => F.Trace(rest, prog, dst, end)>>>>>

def branch.pc(+op: R.Inst, +side: F.Branch, +q: U32, pt: F.Point) -> {Decode.pc(F.next(F.Branch{op, side, q}, pt)) == q : U32}:
  F.Point{_, _, _} = pt
  {==}

def save.pc(+k: U32, pt: F.Point) -> {Decode.pc(F.next(F.Save{k}, pt)) == (Decode.pc(pt) + 1 : U32) : U32}:
  F.Point{P.At{_, _, _}, _, _} = pt
  {==}

def moved(+ms: List<&2, F.Move>, +op: R.Inst, +side: F.Branch, +q: U32, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    +m: F.Move, +rest: List<&2, F.Move>, +eq: {m == F.Branch{op, side, q} : F.Move},
    split: {ms == m <> rest : List<&2, F.Move>}, path: F.Trace(rest, prog, F.next(m, src), end)) ->
    Go(ms, prog, src, q, end):
  +dst = F.next(F.Branch{op, side, q}, src)
  (dst, (branch.pc(op, side, q, src), (quiet.branch(op, side, q, src), (rest, (Leaf.shorter(ms, m, rest, split),
    (%eq : F.Trace(rest, prog, F.next(_, src), end); path))))))

def jump(+ms: List<&2, F.Move>, +q: U32, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    first: Leaf.First(ms, R.IJmp{q}, prog, src, end)) -> Go(ms, prog, src, q, end):
  (+m, ((side, eq), (_, (+rest, (split, path))))) = first
  moved(ms, R.IJmp{q}, side, q, prog, src, end, m, rest, eq, split, path)

def split(+ms: List<&2, F.Move>, +x: U32, +y: U32, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    first: Leaf.First(ms, R.ISplit{x, y}, prog, src, end)) ->
    +Sigma<F.Branch, side => Go(ms, prog, src, Invert.target(side, x, y), end)>:
  (+m, ((+side, eq), (_, (+rest, (parts, path))))) = first
  (side, moved(ms, R.ISplit{x, y}, side, Invert.target(side, x, y), prog, src, end, m, rest, eq, parts, path))

def save(+ms: List<&2, F.Move>, +k: U32, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    first: Leaf.First(ms, R.ISave{k}, prog, src, end)) -> Go(ms, prog, src, (Decode.pc(src) + 1 : U32), end):
  (+m, (eq, (_, (+rest, (parts, path))))) = first
  +dst = F.next(F.Save{k}, src)
  (dst, (save.pc(k, src), (quiet.save(k, src), (rest, (Leaf.shorter(ms, m, rest, parts),
    (%eq : F.Trace(rest, prog, F.next(_, src), end); path))))))
