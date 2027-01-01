import Base
import ./regex.bend as R
import ./pike-closure-mask-proof.bend as M
import ./pike-closure-mask-run-proof.bend as Run
import ./pike-closure-project-proof.bend as Project
import ./pike-scan-mask-proof.bend as Scan
import ./pike-mask-stable-proof.bend as Stable
import ./pike-frontier-bound-proof.bend as Frontier
import ./scan-successor-proof.bend as Bounds
import ./closure-coverage-proof.bend as C
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import ./pike-skip-proof.bend as Plain
import ./dfa-search-proof.bend as DfaSearch
import ./closure-budget-proof.bend as Budget
import ../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as N

def root(+init: List<&2, Maybe<&2, U32>>) -> List<&2, R.Th>:
  [R.Th{0, init}]

def append.nil(xs: List<&2, R.Th>) -> {List.append(&2, R.Th, xs, Nil{}) == xs : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => h <> ys, List.append(&2, R.Th, t, Nil{}), t, append.nil(t))

def project.seed(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +mask: R.Trie<Unit>) ->
    {M.filter(R.seed(best, xs, init), mask) == List.append(&2, R.Th, M.filter(xs, mask), M.filter(R.seed(best, Nil{}, init), mask)) : List<&2, R.Th>}:
  match best:
    case None{}:
      M.append(xs, root(init), mask)
    case Some{_}:
      Equal.sym(List<&2, R.Th>, List.append(&2, R.Th, M.filter(xs, mask), Nil{}), M.filter(xs, mask), append.nil(M.filter(xs, mask)))

def projected(sc: R.Sc, +init: List<&2, Maybe<&2, U32>>, +mask: R.Trie<Unit>) -> List<&2, R.Th>:
  R.Sc{items, +best, _} = sc
  List.append(&2, R.Th, List.reverse(&2, R.Th, items), M.filter(R.seed(best, Nil{}, init), mask))

def prepares(sc: R.Sc, +init: List<&2, Maybe<&2, U32>>, +mask: R.Trie<Unit>) ->
    {M.filter(Frontier.prepared(sc, init), mask) == projected(Scan.view(sc, mask), init, mask) : List<&2, R.Th>}:
  R.Sc{+items, +best, _} = sc
  +suffix = M.filter(R.seed(best, Nil{}, init), mask)
  +l = List.reverse(&2, R.Th, items)
  Equal.trans(List<&2, R.Th>, M.filter(R.seed(best, l, init), mask), List.append(&2, R.Th, M.filter(l, mask), suffix),
    List.append(&2, R.Th, List.reverse(&2, R.Th, M.filter(items, mask)), suffix), project.seed(best, l, init, mask),
    Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ys => List.append(&2, R.Th, ys, suffix), M.filter(l, mask),
      List.reverse(&2, R.Th, M.filter(items, mask)), Project.reverse(items, Nil{}, mask)))

def stage(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +mask: R.Trie<Unit>, +after: R.Trie<Unit>,
    +left: List<&2, R.Th>, +right: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +code: C.Bounded<xs>,
    closed: Stable.Closed(W.length(xs), Run.graph(xs, prev, next), mask), table: Scan.Safe(W.length(xs), Scan.Transition{Run.prog(xs), next, mask, after}),
    +la: Frontier.Bounds(left, W.length(xs)), +lb: Frontier.Bounds(right, W.length(xs)),
    kept: {M.filter(left, mask) == M.filter(right, mask) : List<&2, R.Th>}) ->
    {Scan.result(R.close(Project.fuel(xs), Run.prog(xs), pos, prev, next, Project.start(left)), Run.prog(xs), next, after, R.Sc{Nil{}, best, False{}}) ==
      Scan.result(R.close(Project.fuel(xs), Run.prog(xs), pos, prev, next, Project.start(right)), Run.prog(xs), next, after, R.Sc{Nil{}, best, False{}}) : R.Sc}:
  +n = W.length(xs)
  +f = Project.fuel(xs)
  +prog = Run.prog(xs)
  +a = R.close(f, prog, pos, prev, next, Project.start(left))
  +b = R.close(f, prog, pos, prev, next, Project.start(right))
  Scan.agree(a, b, prog, next, mask, after, n, R.Sc{Nil{}, best, False{}}, table,
    Bounds.closure.bounded(f, xs, pos, prev, next, Project.start(left), code, Project.bounds.live(left, n, la), Unit{}),
    Bounds.closure.bounded(f, xs, pos, prev, next, Project.start(right), code, Project.bounds.live(right, n, lb), Unit{}),
    Project.close(xs, pos, prev, next, mask, left, right, code, closed, la, lb, kept))

def head(ms: List<&2, R.Trie<Unit>>) -> R.Trie<Unit>:
  match ms:
    case Nil{}:
      R.TTip{}
    case Con{m, _}:
      m

def rest(ms: List<&2, R.Trie<Unit>>) -> List<&2, R.Trie<Unit>>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{_, more}:
      more

def At(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +now: R.Trie<Unit>, +after: R.Trie<Unit>) -> Data:
  +Sigma<Stable.Closed(W.length(xs), Run.graph(xs, prev, next), now),
    _ => Scan.Safe(W.length(xs), Scan.Transition{Run.prog(xs), next, now, after})>

def Chain(s: String, +xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +now: R.Trie<Unit>, +ms: List<&2, R.Trie<Unit>>) -> Data:
  match s:
    case SNil{}:
      At(xs, prev, None{}, now, head(ms))
    case SCon{+c, t}:
      +Sigma<At(xs, prev, Some{c}, now, head(ms)), _ => Chain(t, xs, Some{c}, head(ms), rest(ms))>

def frontier(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>) -> List<&2, R.Th>:
  R.close(Project.fuel(xs), Run.prog(xs), pos, prev, next, Project.start(seeds))

def raw(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> R.Sc:
  R.scan(frontier(xs, pos, prev, next, seeds), Run.prog(xs), next, False{}, R.Sc{Nil{}, best, False{}})

def state(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> R.Vm:
  R.Vm{frontier(xs, pos, prev, next, seeds), best}

def best.view(sc: R.Sc, +mask: R.Trie<Unit>) ->
    {R.run.end(sc) == R.run.end(Scan.view(sc, mask)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  R.Sc{_, _, _} = sc
  {==}

def stage.same(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +now: R.Trie<Unit>, +after: R.Trie<Unit>,
    +left: List<&2, R.Th>, +right: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +later: Maybe<&2, List<&2, Maybe<&2, U32>>>, code: C.Bounded<xs>,
    at: At(xs, prev, next, now, after), la: Frontier.Bounds(left, W.length(xs)), lb: Frontier.Bounds(right, W.length(xs)),
    eq: {prior == later : Maybe<&2, List<&2, Maybe<&2, U32>>>}, kept: {M.filter(left, now) == M.filter(right, now) : List<&2, R.Th>}) ->
    {Scan.view(raw(xs, pos, prev, next, left, prior), after) == Scan.view(raw(xs, pos, prev, next, right, later), after) : R.Sc}:
  (closed, table) = at
  %eq : {Scan.view(raw(xs, pos, prev, next, left, prior), after) == Scan.view(raw(xs, pos, prev, next, right, _), after) : R.Sc}
  stage(xs, pos, prev, next, now, after, left, right, prior, code, closed, table, la, lb, kept)

def Answer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def best.same(+a: R.Sc, +b: R.Sc, +mask: R.Trie<Unit>, exact: {Scan.view(a, mask) == Scan.view(b, mask) : R.Sc}) ->
    {R.run.end(a) == R.run.end(b) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +l = Scan.view(a, mask)
  +r = Scan.view(b, mask)
  Equal.trans(Answer(), R.run.end(a), R.run.end(l), R.run.end(b), best.view(a, mask),
    Equal.trans(Answer(), R.run.end(l), R.run.end(r), R.run.end(b), Equal.cong(R.Sc, Answer(), R.run.end, l, r, exact),
      Equal.sym(Answer(), R.run.end(b), R.run.end(r), best.view(b, mask))))

def prepares.same(+a: R.Sc, +b: R.Sc, +init: List<&2, Maybe<&2, U32>>, +mask: R.Trie<Unit>, exact: {Scan.view(a, mask) == Scan.view(b, mask) : R.Sc}) ->
    {M.filter(Frontier.prepared(a, init), mask) == M.filter(Frontier.prepared(b, init), mask) : List<&2, R.Th>}:
  +l = Scan.view(a, mask)
  +r = Scan.view(b, mask)
  +lhs = M.filter(Frontier.prepared(a, init), mask)
  +rhs = M.filter(Frontier.prepared(b, init), mask)
  Equal.trans(List<&2, R.Th>, lhs, projected(l, init, mask), rhs, prepares(a, init, mask),
    Equal.trans(List<&2, R.Th>, projected(l, init, mask), projected(r, init, mask), rhs,
      Equal.cong(R.Sc, List<&2, R.Th>, s => projected(s, init, mask), l, r, exact),
      Equal.sym(List<&2, R.Th>, rhs, projected(r, init, mask), prepares(b, init, mask))))

def answer(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Maybe<&2, List<&2, Maybe<&2, U32>>>:
  R.run(1n+String.length(s), s, Run.prog(xs), Project.fuel(xs), init, None{}, None{}, None{}, False{}, pos,
    state(xs, pos, prev, String.get(s, 0n), seeds, best))

def next.state(sc: R.Sc, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) ->
    {R.run.close(sc, Run.prog(xs), Project.fuel(xs), init, None{}, pos, prev, next) ==
      state(xs, pos, prev, next, Frontier.prepared(sc, init), R.run.end(sc)) : R.Vm}:
  match sc:
    case R.Sc{Nil{}, None{}, _}:
      {==}
    case R.Sc{Nil{}, Some{_}, _}:
      {==}
    case R.Sc{Con{_, _}, _, _}:
      {==}

def one(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +seeds: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {answer(SCon{Chr{x}, s}, xs, pos, prev, seeds, init, best) ==
      answer(s, xs, (pos + 1 : U32), Some{Chr{x}}, Frontier.prepared(raw(xs, pos, prev, Some{Chr{x}}, seeds, best), init), init,
        R.run.end(raw(xs, pos, prev, Some{Chr{x}}, seeds, best))) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +p = (pos + 1 : U32)
  +prog = Run.prog(xs)
  +f = Project.fuel(xs)
  +c : Maybe<&2, Char> = Some{Chr{x}}
  +next = String.get(s, 0n)
  +st = state(xs, pos, prev, c, seeds, best)
  +sc = raw(xs, pos, prev, c, seeds, best)
  %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, answer(SCon{Chr{x}, s}, xs, pos, prev, seeds, init, best),
    R.run(1n+String.length(s), s, prog, f, init, None{}, None{}, None{}, False{}, p, R.run.close(sc, prog, f, init, None{}, p, c, next)),
    Plain.plain.step(String.length(s), s, x, prog, f, init, False{}, pos, st)) :
    {_ == answer(s, xs, p, c, Frontier.prepared(sc, init), init, R.run.end(sc)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
  Equal.cong(R.Vm, Maybe<&2, List<&2, Maybe<&2, U32>>>,
    vm => R.run(1n+String.length(s), s, prog, f, init, None{}, None{}, None{}, False{}, p, vm),
    R.run.close(sc, prog, f, init, None{}, p, c, next), state(xs, p, c, next, Frontier.prepared(sc, init), R.run.end(sc)),
    next.state(sc, xs, p, c, next, init))

def agrees(s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +now: R.Trie<Unit>, +ms: List<&2, R.Trie<Unit>>,
    +left: List<&2, R.Th>, +right: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +later: Maybe<&2, List<&2, Maybe<&2, U32>>>, +code: C.Bounded<xs>,
    +zero: Target.At(W.length(xs), 0), cert: Chain(s, xs, prev, now, ms),
    +la: Frontier.Bounds(left, W.length(xs)), +lb: Frontier.Bounds(right, W.length(xs)),
    eq: {prior == later : Maybe<&2, List<&2, Maybe<&2, U32>>>}, kept: {M.filter(left, now) == M.filter(right, now) : List<&2, R.Th>}) ->
    {answer(s, xs, pos, prev, left, init, prior) == answer(s, xs, pos, prev, right, init, later) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match s:
    case SNil{}:
      best.same(raw(xs, pos, prev, None{}, left, prior), raw(xs, pos, prev, None{}, right, later), head(ms),
        stage.same(xs, pos, prev, None{}, now, head(ms), left, right, prior, later, code, cert, la, lb, eq, kept))
    case SCon{Chr{+x}, +tail}:
      (first, more) = cert
      +p = (pos + 1 : U32)
      +c : Maybe<&2, Char> = Some{Chr{x}}
      +a = raw(xs, pos, prev, c, left, prior)
      +b = raw(xs, pos, prev, c, right, later)
      +after = head(ms)
      +n = W.length(xs)
      +matching = stage.same(xs, pos, prev, c, now, after, left, right, prior, later, code, first, la, lb, eq, kept)
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, answer(SCon{Chr{x}, tail}, xs, pos, prev, left, init, prior),
        answer(tail, xs, p, c, Frontier.prepared(a, init), init, R.run.end(a)), one(tail, xs, pos, prev, x, left, init, prior)) :
        {_ == answer(SCon{Chr{x}, tail}, xs, pos, prev, right, init, later) : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, answer(SCon{Chr{x}, tail}, xs, pos, prev, right, init, later),
        answer(tail, xs, p, c, Frontier.prepared(b, init), init, R.run.end(b)), one(tail, xs, pos, prev, x, right, init, later)) :
        {answer(tail, xs, p, c, Frontier.prepared(a, init), init, R.run.end(a)) == _ : Maybe<&2, List<&2, Maybe<&2, U32>>>}
      agrees(tail, xs, p, c, after, rest(ms), Frontier.prepared(a, init), Frontier.prepared(b, init), init, R.run.end(a), R.run.end(b),
        code, zero, more,
        Frontier.prepare(a, init, n, Bounds.successors.bounded(xs, pos, prev, c, False{}, left, prior, code, Project.bounds.live(left, n, la)), zero),
        Frontier.prepare(b, init, n, Bounds.successors.bounded(xs, pos, prev, c, False{}, right, later, code, Project.bounds.live(right, n, lb)), zero),
        best.same(a, b, after, matching), prepares.same(a, b, init, after, matching))

def rooted(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) -> Answer():
  Plain.plain.seed(s, Run.prog(xs), Project.fuel(xs), init, False{}, pos, prev)

def empty.advance(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +init: List<&2, Maybe<&2, U32>>) ->
    {answer(SCon{Chr{x}, s}, xs, pos, prev, Nil{}, init, None{}) == rooted(s, xs, (pos + 1 : U32), Some{Chr{x}}, init) : Answer()}:
  +prog = Run.prog(xs)
  +f = Project.fuel(xs)
  +c : Maybe<&2, Char> = Some{Chr{x}}
  %Equal.sym(List<&2, R.Th>, frontier(xs, pos, prev, c, Nil{}), Nil{}, DfaSearch.close.empty(f, prog, pos, prev, c)) :
    {R.run(1n+String.length(SCon{Chr{x}, s}), SCon{Chr{x}, s}, prog, f, init, None{}, None{}, None{}, False{}, pos, R.Vm{_, None{}}) ==
      rooted(s, xs, (pos + 1 : U32), c, init) : Answer()}
  Plain.plain.step(String.length(s), s, x, prog, f, init, False{}, pos, R.Vm{Nil{}, None{}})

def root.dead(+s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +x: U32, +init: List<&2, Maybe<&2, U32>>,
    +now: R.Trie<Unit>, +ms: List<&2, R.Trie<Unit>>, code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0),
    cert: Chain(SCon{Chr{x}, s}, xs, prev, now, ms), off: {Budget.marked(now, 0) == False{} : Bool}) ->
    {rooted(SCon{Chr{x}, s}, xs, pos, prev, init) == rooted(s, xs, (pos + 1 : U32), Some{Chr{x}}, init) : Answer()}:
  +n = W.length(xs)
  +text : String = SCon{Chr{x}, s}
  +empty = answer(text, xs, pos, prev, Nil{}, init, None{})
  Equal.trans(Answer(), rooted(text, xs, pos, prev, init), empty, rooted(s, xs, (pos + 1 : U32), Some{Chr{x}}, init),
    agrees(text, xs, pos, prev, now, ms, root(init), Nil{}, init, None{}, None{}, code, zero, cert,
      ((zero, Unit{}), N.succ_le_succ(0n, n, N.zero_le(n))), (Unit{}, N.zero_le(1n+n)), {==}, Run.no.thread(now, 0, init, Nil{}, off)),
    empty.advance(s, xs, pos, prev, x, init))

def Discarded(pre: String, +now: R.Trie<Unit>, +ms: List<&2, R.Trie<Unit>>) -> Data:
  match pre:
    case SNil{}:
      Unit
    case SCon{_, tail}:
      +Sigma<{Budget.marked(now, 0) == False{} : Bool}, _ => Discarded(tail, head(ms), rest(ms))>

def last(pre: String, +prev: Maybe<&2, Char>) -> Maybe<&2, Char>:
  match pre:
    case SNil{}:
      prev
    case SCon{c, tail}:
      last(tail, Some{c})

# Every discarded root is dead on the actual remaining text, not just the next character.
def restart(pre: String, +s: String, +xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>,
    +now: R.Trie<Unit>, +ms: List<&2, R.Trie<Unit>>, +code: C.Bounded<xs>, +zero: Target.At(W.length(xs), 0),
    +cert: Chain(pre ++ s, xs, prev, now, ms), dead: Discarded(pre, now, ms)) ->
    {rooted(pre ++ s, xs, pos, prev, init) == rooted(s, xs, Packed.advance(String.length(pre), pos), last(pre, prev), init) : Answer()}:
  match pre:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +tail}:
      (+at, +next) = cert
      (off, more) = dead
      +p = (pos + 1 : U32)
      +c : Maybe<&2, Char> = Some{Chr{x}}
      Equal.trans(Answer(), rooted(SCon{Chr{x}, tail ++ s}, xs, pos, prev, init), rooted(tail ++ s, xs, p, c, init),
        rooted(s, xs, Packed.advance(String.length(tail), p), last(tail, c), init),
        root.dead(tail ++ s, xs, pos, prev, x, init, now, ms, code, zero, (at, next), off),
        restart(tail, s, xs, p, c, init, head(ms), rest(ms), code, zero, next, more))
