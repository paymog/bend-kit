import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-forward-proof.bend as F
import ./pike-path-decode-proof.bend as Decode
import ./pike-move-invert-proof.bend as Invert
import ./pike-path-text-proof.bend as Text
import ./emit-accept-proof.bend as End
import ./ast-match-model.bend as D
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Derives(+n: R.Node, +src: F.Point, +dst: F.Point, +s: String) -> Data:
  +Sigma<Text.HasText(s, src, dst), _ => +Sigma<Nat, f => D.Accepts(f, n, s, Text.prev(src), Text.rest(dst))>>

def count(ms: List<&2, F.Move>) -> Nat:
  List.length(&2, F.Move, ms)

def Body(+ms: List<&2, F.Move>, +n: R.Node, +prog: R.Trie<R.Inst>, +src: F.Point, +exit: U32, +end: F.Point) -> Data:
  +Sigma<F.Point, dst => +Sigma<{Decode.pc(dst) == exit : U32}, _ => +Sigma<String, s => +Sigma<Derives(n, src, dst, s), _ =>
    +Sigma<List<&2, F.Move>, rest => +Sigma<N.le(count(rest), count(ms)), _ => F.Trace(rest, prog, dst, end)>>>>>>

def First(+ms: List<&2, F.Move>, +i: R.Inst, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point) -> Data:
  +Sigma<F.Move, m => +Sigma<Invert.MoveFor(i, m), _ => +Sigma<F.Step(m, prog, src), _ =>
    +Sigma<List<&2, F.Move>, rest => +Sigma<{ms == m <> rest : List<&2, F.Move>}, _ => F.Trace(rest, prog, F.next(m, src), end)>>>>>

def same.op(+find: Maybe<&2, R.Inst>, +a: R.Inst, +b: R.Inst,
    x: {find == Some{a} : Maybe<&2, R.Inst>}, y: {find == Some{b} : Maybe<&2, R.Inst>}) -> {a == b : R.Inst}:
  Equal.cong(Maybe<&2, R.Inst>, R.Inst, End.get, Some{a}, Some{b},
    Equal.trans(Maybe<&2, R.Inst>, Some{a}, find, Some{b}, Equal.sym(Maybe<&2, R.Inst>, find, Some{a}, x), y))

def outside(+i: R.Inst, nonmatch: {End.is.match(i) == False{} : Bool}, eq: {i == R.IMatch{} : R.Inst}) -> Empty:
  B.false_ne_true()(Equal.trans(Bool, False{}, End.is.match(i), True{}, Equal.sym(Bool, End.is.match(i), False{}, nonmatch),
    Equal.cong(R.Inst, Bool, End.is.match, i, R.IMatch{}, eq)))

def first(ms: List<&2, F.Move>, +i: R.Inst, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    nonmatch: {End.is.match(i) == False{} : Bool}, begin: {R.trie.at(R.Inst, prog, Decode.pc(src)) == Some{i} : Maybe<&2, R.Inst>},
    final: {R.trie.at(R.Inst, prog, Decode.pc(end)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>},
    path: F.Trace(ms, prog, src, end)) -> First(ms, i, prog, src, end):
  match ms:
    case Nil{}:
      +at = R.trie.at(R.Inst, prog, Decode.pc(src))
      Empty.absurd(First(Nil{}, i, prog, src, end), outside(i, nonmatch, same.op(at, i, R.IMatch{}, begin,
        (%Equal.sym(F.Point, src, end, path) : {R.trie.at(R.Inst, prog, Decode.pc(_)) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}; final))))
    case Con{+m, +rest}:
      (+step, path) = path
      +at = R.trie.at(R.Inst, prog, Decode.pc(src))
      (m, (Invert.invert(m, prog, src, i, step, same.op(at, Decode.opcode(m), i, Decode.lookup(m, prog, src, step), begin)), (step, (rest, ({==}, path)))))

def shorter(+ms: List<&2, F.Move>, +m: F.Move, +rest: List<&2, F.Move>, eq: {ms == m <> rest : List<&2, F.Move>}) ->
    N.lt(count(rest), count(ms)):
  %Equal.sym(List<&2, F.Move>, ms, m <> rest, eq) : N.lt(count(rest), count(_))
  N.lt_succ_self(count(rest))

def empty(+ms: List<&2, F.Move>, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point, path: F.Trace(ms, prog, src, end)) ->
    Body(ms, R.NEmpty{}, prog, src, Decode.pc(src), end):
  (src, ({==}, (SNil{}, ((({==}, {==}), (1n, {==})), (ms, (N.le_refl(count(ms)), path))))))

def singleton(+src: F.Point, +dst: F.Point, +c: U32,
    head: {String.get(Text.rest(src), 0n) == Some{Chr{c}} : Maybe<&2, Char>},
    tail: {F.tail(Text.rest(src)) == Text.rest(dst) : String}, prev: {Text.prev(dst) == Some{Chr{c}} : Maybe<&2, Char>}) ->
    Text.HasText(SCon{Chr{c}, SNil{}}, src, dst):
  (Text.char.text(Text.rest(src), c, SNil{}, Text.rest(dst), head, tail), prev)

def consume(+ms: List<&2, F.Move>, +c: U32, +neg: Bool, +items: List<&2, R.Item>, +prog: R.Trie<R.Inst>, src: F.Point, +end: F.Point,
    +rest: List<&2, F.Move>, small: N.le(count(rest), count(ms)), step: F.Step(F.Char{c, neg, items}, prog, src),
    path: F.Trace(rest, prog, F.next(F.Char{c, neg, items}, src), end)) ->
    Body(ms, R.NSet{neg, items}, prog, src, (Decode.pc(src) + 1 : U32), end):
  F.Point{P.At{+pos, +prev, +s}, +pc, +caps} = src
  (_, (head, holds)) = step
  +here : F.Point = F.Point{P.At{pos, prev, s}, pc, caps}
  +dst = F.next(F.Char{c, neg, items}, here)
  (dst, ({==}, (SCon{Chr{c}, SNil{}}, ((singleton(here, dst, c, head, {==}, {==}), (1n, (c, ({==}, holds)))), (rest, (small, path))))))

def set(+ms: List<&2, F.Move>, +neg: Bool, +items: List<&2, R.Item>, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    pre: First(ms, R.ISet{neg, items}, prog, src, end)) -> Body(ms, R.NSet{neg, items}, prog, src, (Decode.pc(src) + 1 : U32), end):
  (+m, ((+c, +eq), (step, (+rest, (split, path))))) = pre
  consume(ms, c, neg, items, prog, src, end, rest, N.le_of_lt(count(rest), count(ms), shorter(ms, m, rest, split)),
    (%eq : F.Step(_, prog, src); step), (%eq : F.Trace(rest, prog, F.next(_, src), end); path))

def check(+ms: List<&2, F.Move>, +k: U32, +prog: R.Trie<R.Inst>, src: F.Point, +end: F.Point, +rest: List<&2, F.Move>,
    small: N.le(count(rest), count(ms)), step: F.Step(F.Assert{k}, prog, src), path: F.Trace(rest, prog, F.next(F.Assert{k}, src), end)) ->
    Body(ms, R.NAssert{k}, prog, src, (Decode.pc(src) + 1 : U32), end):
  F.Point{P.At{+pos, +prev, +s}, +pc, +caps} = src
  (_, holds) = step
  +dst : F.Point = F.Point{P.At{pos, prev, s}, (pc + 1 : U32), caps}
  (dst, ({==}, (SNil{}, ((({==}, {==}), (1n, ({==}, holds))), (rest, (small, path))))))

def assertion(+ms: List<&2, F.Move>, +k: U32, +prog: R.Trie<R.Inst>, +src: F.Point, +end: F.Point,
    pre: First(ms, R.IAssert{k}, prog, src, end)) -> Body(ms, R.NAssert{k}, prog, src, (Decode.pc(src) + 1 : U32), end):
  (+m, (+eq, (step, (+rest, (split, path))))) = pre
  check(ms, k, prog, src, end, rest, N.le_of_lt(count(rest), count(ms), shorter(ms, m, rest, split)),
    (%eq : F.Step(_, prog, src); step), (%eq : F.Trace(rest, prog, F.next(_, src), end); path))
