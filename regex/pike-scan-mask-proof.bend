import Base
import ./regex.bend as R
import ./pike-closure-mask-proof.bend as M
import ./closure-budget-proof.bend as Budget
import ./closure-drain-proof.bend as Drain
import ./pike-proof-table.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def view(st: R.Sc, +mask: R.Trie<Unit>) -> R.Sc:
  R.Sc{items, best, stop} = st
  R.Sc{M.filter(items, mask), best, stop}

def consumes(c: Maybe<&2, Char>, neg: Bool, set: List<&2, R.Item>) -> Bool:
  match c:
    case None{}:
      False{}
    case Some{Chr{+x}}:
      Bool.xor(neg, R.items.has(set, x))

def matters(i: Maybe<&2, R.Inst>, c: Maybe<&2, Char>, +p: U32, mask: R.Trie<Unit>) -> Bool:
  match i:
    case Some{R.IMatch{}}:
      True{}
    case Some{R.ISet{neg, set}}:
      Bool.and(consumes(c, neg, set), Budget.marked(mask, (p + 1 : U32)))
    case _:
      False{}

type Transition is Data:
  Transition{prog: R.Trie<R.Inst>, char: Maybe<&2, Char>, before: R.Trie<Unit>, after: R.Trie<Unit>}

def CellAt(on: Bool, i: Maybe<&2, R.Inst>, c: Maybe<&2, Char>, p: U32, mask: R.Trie<Unit>) -> Data:
  match on:
    case True{}:
      Unit
    case False{}:
      {matters(i, c, p, mask) == False{} : Bool}

def Cell(+v: Transition, +p: U32) -> Data:
  Transition{prog, c, before, after} = v
  CellAt(Budget.marked(before, p), R.trie.at(R.Inst, prog, p), c, p, after)

def Safe(n: Nat, v: Transition) -> Data:
  T.Table(Transition, Cell, n, v)

def safe(+n: Nat, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +before: R.Trie<Unit>, +after: R.Trie<Unit>, +p: U32,
    live: N.lt(U32.to_nat(p), n), off: {Budget.marked(before, p) == False{} : Bool}, tab: Safe(n, Transition{prog, c, before, after})) ->
    {matters(R.trie.at(R.Inst, prog, p), c, p, after) == False{} : Bool}:
  %off : CellAt(_, R.trie.at(R.Inst, prog, p), c, p, after)
  T.word(Transition, Cell, n, p, Transition{prog, c, before, after}, tab, live)

def char.exact(c: Maybe<&2, Char>, +neg: Bool, +set: List<&2, R.Item>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {R.scan.char(c, neg, set, p, caps, items, best) == R.scan.set(consumes(c, neg, set), p, caps, items, best) : R.Sc}:
  match c:
    case None{}:
      {==}
    case Some{Chr{_}}:
      {==}

def map.set(hit: Bool, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {view(R.scan.set(hit, p, caps, items, best), mask) ==
      R.Sc{M.keep(Bool.and(hit, Budget.marked(mask, (p + 1 : U32))), R.Th{(p + 1 : U32), caps}, M.filter(items, mask)), best, False{}} : R.Sc}:
  match hit:
    case False{}:
      {==}
    case True{}:
      {==}

def projected.inst(i: Maybe<&2, R.Inst>, c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> R.Sc:
  match i:
    case Some{R.IMatch{}}:
      R.Sc{items, Some{caps}, True{}}
    case _:
      R.Sc{M.keep(matters(i, c, p, mask), R.Th{(p + 1 : U32), caps}, items), best, False{}}

def map.inst(i: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {view(R.scan.inst(i, c, False{}, p, caps, items, best), mask) == projected.inst(i, c, mask, p, caps, M.filter(items, mask), best) : R.Sc}:
  match i:
    case Some{R.ISet{+neg, +set}}:
      +hit = consumes(c, neg, set)
      %Equal.sym(R.Sc, R.scan.char(c, neg, set, p, caps, items, best), R.scan.set(hit, p, caps, items, best), char.exact(c, neg, set, p, caps, items, best)) :
        {view(_, mask) == projected.inst(Some{R.ISet{neg, set}}, c, mask, p, caps, M.filter(items, mask), best) : R.Sc}
      map.set(hit, mask, p, caps, items, best)
    case Some{R.IMatch{}}:
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case None{}:
      {==}

def projected(st: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>) -> R.Sc:
  match st:
    case R.Sc{items, best, True{}}:
      R.Sc{items, best, True{}}
    case R.Sc{items, best, False{}}:
      projected.inst(R.trie.at(R.Inst, prog, p), c, mask, p, caps, items, best)

def step(+st: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +p: U32, +caps: List<&2, Maybe<&2, U32>>) -> R.Sc:
  R.scan.step(st, R.Th{p, caps}, prog, c, False{})

def map.step(st: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>) ->
    {view(step(st, prog, c, p, caps), mask) == projected(view(st, mask), prog, c, mask, p, caps) : R.Sc}:
  match st:
    case R.Sc{_, _, True{}}:
      {==}
    case R.Sc{items, best, False{}}:
      map.inst(R.trie.at(R.Inst, prog, p), c, mask, p, caps, items, best)

def drop.inst(i: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, off: {matters(i, c, p, mask) == False{} : Bool}) ->
    {projected.inst(i, c, mask, p, caps, items, best) == R.Sc{items, best, False{}} : R.Sc}:
  match i:
    case Some{R.IMatch{}}:
      Empty.absurd({R.Sc{items, Some{caps}, True{}} == R.Sc{items, best, False{}} : R.Sc}, Budget.impossible(off))
    case Some{R.ISet{+neg, +set}}:
      %Equal.sym(Bool, matters(Some{R.ISet{neg, set}}, c, p, mask), False{}, off) :
        {R.Sc{M.keep(_, R.Th{(p + 1 : U32), caps}, items), best, False{}} == R.Sc{items, best, False{}} : R.Sc}
      {==}
    case Some{R.IAssert{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case None{}:
      {==}

def drop.projected(st: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    off: {matters(R.trie.at(R.Inst, prog, p), c, p, mask) == False{} : Bool}) ->
    {projected(st, prog, c, mask, p, caps) == st : R.Sc}:
  match st:
    case R.Sc{_, _, True{}}:
      {==}
    case R.Sc{items, best, False{}}:
      drop.inst(R.trie.at(R.Inst, prog, p), c, mask, p, caps, items, best, off)

def drop.step(+st: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    off: {matters(R.trie.at(R.Inst, prog, p), c, p, mask) == False{} : Bool}) ->
    {view(step(st, prog, c, p, caps), mask) == view(st, mask) : R.Sc}:
  +cur = view(st, mask)
  Equal.trans(R.Sc, view(step(st, prog, c, p, caps), mask), projected(cur, prog, c, mask, p, caps), cur,
    map.step(st, prog, c, mask, p, caps), drop.projected(cur, prog, c, mask, p, caps, off))

def agree.step(+left: R.Sc, +right: R.Sc, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    equal: {view(left, mask) == view(right, mask) : R.Sc}) ->
    {view(step(left, prog, c, p, caps), mask) == view(step(right, prog, c, p, caps), mask) : R.Sc}:
  +ls = view(step(left, prog, c, p, caps), mask)
  +rs = view(step(right, prog, c, p, caps), mask)
  +ll = projected(view(left, mask), prog, c, mask, p, caps)
  +rr = projected(view(right, mask), prog, c, mask, p, caps)
  Equal.trans(R.Sc, ls, ll, rs, map.step(left, prog, c, mask, p, caps),
    Equal.trans(R.Sc, ll, rr, rs, Equal.cong(R.Sc, R.Sc, s => projected(s, prog, c, mask, p, caps), view(left, mask), view(right, mask), equal),
      Equal.sym(R.Sc, rs, rr, map.step(right, prog, c, mask, p, caps))))

def result(+xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +s: R.Sc) -> R.Sc:
  view(R.scan(xs, prog, c, False{}, s), mask)

def agree.scan(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +mask: R.Trie<Unit>, +l: R.Sc, +r: R.Sc,
    equal: {view(l, mask) == view(r, mask) : R.Sc}) -> {result(xs, prog, c, mask, l) == result(xs, prog, c, mask, r) : R.Sc}:
  match xs:
    case Nil{}:
      equal
    case Con{R.Th{+p, +caps}, rest}:
      agree.scan(rest, prog, c, mask, step(l, prog, c, p, caps), step(r, prog, c, p, caps), agree.step(l, r, prog, c, mask, p, caps, equal))

def kept(on: Bool, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +b: R.Trie<Unit>, +a: R.Trie<Unit>, +p: U32, +caps: List<&2, Maybe<&2, U32>>,
    +xs: List<&2, R.Th>, +s: R.Sc, flag: {Budget.marked(b, p) == on : Bool}, dead: {on == False{} : Bool} ->
      {matters(R.trie.at(R.Inst, prog, p), c, p, a) == False{} : Bool},
    same: {result(xs, prog, c, a, step(s, prog, c, p, caps)) == result(M.filter(xs, b), prog, c, a, step(s, prog, c, p, caps)) : R.Sc}) ->
    {result(R.Th{p, caps} <> xs, prog, c, a, s) == result(M.filter(R.Th{p, caps} <> xs, b), prog, c, a, s) : R.Sc}:
  match on:
    case True{}:
      %Equal.sym(Bool, Budget.marked(b, p), True{}, flag) :
        {result(xs, prog, c, a, step(s, prog, c, p, caps)) == result(M.keep(_, R.Th{p, caps}, M.filter(xs, b)), prog, c, a, s) : R.Sc}
      same
    case False{}:
      %Equal.sym(Bool, Budget.marked(b, p), False{}, flag) :
        {result(xs, prog, c, a, step(s, prog, c, p, caps)) == result(M.keep(_, R.Th{p, caps}, M.filter(xs, b)), prog, c, a, s) : R.Sc}
      +t = M.filter(xs, b)
      +next = step(s, prog, c, p, caps)
      Equal.trans(R.Sc, result(xs, prog, c, a, next), result(t, prog, c, a, next), result(t, prog, c, a, s), same,
        agree.scan(t, prog, c, a, next, s, drop.step(s, prog, c, a, p, caps, dead({==}))))

def scan(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +b: R.Trie<Unit>, +a: R.Trie<Unit>, +n: Nat, +s: R.Sc,
    +tab: Safe(n, Transition{prog, c, b, a}), valid: Drain.Live(xs, n)) ->
    {result(xs, prog, c, a, s) == result(M.filter(xs, b), prog, c, a, s) : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+p, +caps}, +rest}:
      (head, tail) = valid
      +on = Budget.marked(b, p)
      kept(on, prog, c, b, a, p, caps, rest, s, {==}, off => safe(n, prog, c, b, a, p, head, off, tab),
        scan(rest, prog, c, b, a, n, step(s, prog, c, p, caps), tab, tail))

def agree(+xs: List<&2, R.Th>, +ys: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +b: R.Trie<Unit>, +a: R.Trie<Unit>, +n: Nat, +s: R.Sc,
    +tab: Safe(n, Transition{prog, c, b, a}), lx: Drain.Live(xs, n), ly: Drain.Live(ys, n),
    kept: {M.filter(xs, b) == M.filter(ys, b) : List<&2, R.Th>}) -> {result(xs, prog, c, a, s) == result(ys, prog, c, a, s) : R.Sc}:
  +r = result(M.filter(xs, b), prog, c, a, s)
  +q = result(M.filter(ys, b), prog, c, a, s)
  +y = result(ys, prog, c, a, s)
  Equal.trans(R.Sc, result(xs, prog, c, a, s), r, y, scan(xs, prog, c, b, a, n, s, tab, lx),
    Equal.trans(R.Sc, r, q, y, Equal.cong(List<&2, R.Th>, R.Sc, zs => result(zs, prog, c, a, s), M.filter(xs, b), M.filter(ys, b), kept),
      Equal.sym(R.Sc, y, q, scan(ys, prog, c, b, a, n, s, tab, ly))))
