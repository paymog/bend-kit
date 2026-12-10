import Base
import ./regex.bend as R
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-path-text-proof.bend as T
import ./pike-ast-leaf-proof.bend as Leaf
import ./ast-match-model.bend as D
import ./ast-height-proof.bend as Height
import ../bytes/append-proof.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def prior.append(+x: String, +y: String, +prev: Maybe<&2, Char>) ->
    {D.prior(x ++ y, prev) == D.prior(y, D.prior(x, prev)) : Maybe<&2, Char>}:
  match x:
    case SNil{}:
      {==}
    case SCon{+c, t}:
      prior.append(t, y, Some{c})

def finish.text(+x: String, +y: String, +src: F.Point, +mid: F.Point, +dst: F.Point,
    left: T.HasText(x, src, mid), right: T.HasText(y, mid, dst)) -> T.HasText(x ++ y, src, dst):
  (a, prev) = left
  (b, recent) = right
  ((
    %Equal.sym(String, (x ++ y) ++ T.rest(dst), x ++ (y ++ T.rest(dst)), S.append_assoc(x, y, T.rest(dst))) : {T.rest(src) == _ : String}
    %b : {T.rest(src) == x ++ _ : String}
    a), (
    %Equal.sym(Maybe<&2, Char>, D.prior(x ++ y, T.prev(src)), D.prior(y, D.prior(x, T.prev(src))), prior.append(x, y, T.prev(src))) : {T.prev(dst) == _ : Maybe<&2, Char>}
    %prev : {T.prev(dst) == D.prior(y, _) : Maybe<&2, Char>}
    recent))

def left.accept(+a: R.Node, +f: Nat, +g: Nat, +x: String, +y: String, +src: F.Point, +mid: F.Point, +dst: F.Point,
    shift: {T.rest(mid) == y ++ T.rest(dst) : String}, accept: D.Accepts(f, a, x, T.prev(src), T.rest(mid))) ->
    D.Accepts(Nat.add(f, g), a, x, T.prev(src), y ++ T.rest(dst)):
  %N.add_comm(g, f) : D.Accepts(_, a, x, T.prev(src), y ++ T.rest(dst))
  %shift : D.Accepts(Nat.add(g, f), a, x, T.prev(src), _)
  Height.grow(g, f, a, x, T.prev(src), T.rest(mid), accept)

def right.accept(+b: R.Node, +f: Nat, +g: Nat, +x: String, +y: String, +src: F.Point, +mid: F.Point, +dst: F.Point,
    recent: {T.prev(mid) == D.prior(x, T.prev(src)) : Maybe<&2, Char>}, accept: D.Accepts(g, b, y, T.prev(mid), T.rest(dst))) ->
    D.Accepts(Nat.add(f, g), b, y, D.prior(x, T.prev(src)), T.rest(dst)):
  %recent : D.Accepts(Nat.add(f, g), b, y, _, T.rest(dst))
  Height.grow(f, g, b, y, T.prev(mid), T.rest(dst), accept)

def cat(+a: R.Node, +b: R.Node, +x: String, +y: String, +src: F.Point, +mid: F.Point, +dst: F.Point,
    left: Leaf.Derives(a, src, mid, x), right: Leaf.Derives(b, mid, dst, y)) -> Leaf.Derives(R.NCat{a, b}, src, dst, x ++ y):
  ((+at, +ap), (+f, aa)) = left
  ((+bt, bp), (+g, ab)) = right
  (finish.text(x, y, src, mid, dst, (at, ap), (bt, bp)), (1n+Nat.add(f, g),
    (x, (y, ({==}, (left.accept(a, f, g, x, y, src, mid, dst, bt, aa),
      right.accept(b, f, g, x, y, src, mid, dst, ap, ab)))))))

def plus.more(+g: Bool, +a: R.Node, +x: String, +y: String, +src: F.Point, +mid: F.Point, +dst: F.Point,
    first: Leaf.Derives(a, src, mid, x), next: Leaf.Derives(R.NPlus{g, a}, mid, dst, y)) -> Leaf.Derives(R.NPlus{g, a}, src, dst, x ++ y):
  ((+at, +ap), (+f, aa)) = first
  ((+bt, bp), (+h, ab)) = next
  (finish.text(x, y, src, mid, dst, (at, ap), (bt, bp)), (1n+Nat.add(f, h),
    (x, (y, ({==}, (left.accept(a, f, h, x, y, src, mid, dst, bt, aa),
      (True{}, right.accept(R.NPlus{g, a}, f, h, x, y, src, mid, dst, ap, ab))))))))

def plus.once(+g: Bool, +a: R.Node, +x: String, +src: F.Point, +dst: F.Point, first: Leaf.Derives(a, src, dst, x)) ->
    Leaf.Derives(R.NPlus{g, a}, src, dst, x):
  (txt, (+f, accept)) = first
  (txt, (1n+f, (x, (SNil{}, (Equal.sym(String, x ++ SNil{}, x, S.append_nil(x)), (accept, (False{}, {==})))))))

def cat.finish(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +mid: F.Point,
    +exit: U32, +end: F.Point, +x: String, +rest: List<&2, F.Move>,
    left: Leaf.Derives(a, src, mid, x), short: N.le(Leaf.count(rest), Leaf.count(ms)),
    right: Leaf.Body(rest, b, prog, mid, exit, end)) -> Leaf.Body(ms, R.NCat{a, b}, prog, src, exit, end):
  (+dst, (boundary, (+y, (accept, (+remaining, (small, trace)))))) = right
  (dst, (boundary, (x ++ y, (cat(a, b, x, y, src, mid, dst, left, accept), (remaining,
    (N.le_trans(Leaf.count(remaining), Leaf.count(rest), Leaf.count(ms), small, short), trace))))))

def cat.body(+a: R.Node, +b: R.Node, +ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +cut: U32,
    +exit: U32, +end: F.Point, left: Leaf.Body(ms, a, prog, src, cut, end),
    right: @mid:F.Point -> @rest:List<&2, F.Move> -> {Decode.pc(mid) == cut : U32} ->
      N.le(Leaf.count(rest), Leaf.count(ms)) -> F.Trace(rest, prog, mid, end) -> Leaf.Body(rest, b, prog, mid, exit, end)) ->
    Leaf.Body(ms, R.NCat{a, b}, prog, src, exit, end):
  (+mid, (boundary, (+x, (accept, (+rest, (+short, trace)))))) = left
  cat.finish(a, b, ms, prog, src, mid, exit, end, x, rest, accept, short, right(mid, rest, boundary, short, trace))
