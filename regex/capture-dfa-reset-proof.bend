import Base
import ./regex.bend as R
import ./dfa-step-proof.bend as D
import ./dfa-search-proof.bend as Search
import ./pike-skip-proof.bend as Pike
import bend-mathlib@0.8.0.0/bool.bend as B

type Round<-a: R.Sc, -b: R.Sc> is Data:
  Hit{best: List<&2, Maybe<&2, U32>>, exact: {a == R.Sc{Nil{}, Some{best}, True{}} : R.Sc}}
  More{items: List<&2, R.Th>, any: {a == R.Sc{items, None{}, False{}} : R.Sc}, all: {b == R.Sc{items, None{}, False{}} : R.Sc}}

def next.set(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>) ->
    Round<R.scan.set(ok, pc, caps, items, None{}), R.scan.set(ok, pc, caps, items, None{})>:
  match ok:
    case True{}:
      More{R.Th{(pc + 1 : U32), caps} <> items, {==}, {==}}
    case False{}:
      More{items, {==}, {==}}

def next.char(c: Maybe<&2, Char>, +neg: Bool, +set: List<&2, R.Item>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>) ->
    Round<R.scan.char(c, neg, set, pc, caps, items, None{}), R.scan.char(c, neg, set, pc, caps, items, None{})>:
  match c:
    case None{}:
      More{items, {==}, {==}}
    case Some{Chr{+ch}}:
      next.set(Bool.xor(neg, R.items.has(set, ch)), pc, caps, items)

def next.inst(op: Maybe<&2, R.Inst>, +c: Maybe<&2, Char>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +items: List<&2, R.Th>) ->
    Round<R.scan.inst(op, c, True{}, pc, caps, items, None{}), R.scan.inst(op, c, False{}, pc, caps, items, None{})>:
  match op:
    case Some{R.IMatch{}}:
      Hit{caps, {==}}
    case Some{R.ISet{neg, set}}:
      next.char(c, neg, set, pc, caps, items)
    case Some{R.ISave{_}}:
      More{items, {==}, {==}}
    case Some{R.IAssert{_}}:
      More{items, {==}, {==}}
    case Some{R.IJmp{_}}:
      More{items, {==}, {==}}
    case Some{R.ISplit{_, _}}:
      More{items, {==}, {==}}
    case None{}:
      More{items, {==}, {==}}

def stopped(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {R.scan(xs, prog, c, True{}, R.Sc{items, best, True{}}) == R.Sc{items, best, True{}} : R.Sc}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, t}:
      stopped(t, prog, c, items, best)

def Stable(+a: R.Sc, +b: R.Sc) -> Type:
  {R.dt.hit(R.dt.of(a)) == False{} : Bool} ->
    (&xs:List<&2, R.Th> -> {b == R.Sc{xs, None{}, False{}} : R.Sc} & {a == b : R.Sc})

def next.scan(+xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +a: R.Sc, +b: R.Sc, change: Round<a, b>,
    keep: @+items:List<&2, R.Th> -> Stable(R.scan(xs, prog, c, True{}, R.Sc{items, None{}, False{}}),
      R.scan(xs, prog, c, False{}, R.Sc{items, None{}, False{}}))) ->
    Stable(R.scan(xs, prog, c, True{}, a), R.scan(xs, prog, c, False{}, b)):
  match change:
    case Hit{+best, same}:
      %Equal.sym(R.Sc, a, R.Sc{Nil{}, Some{best}, True{}}, same) : Stable(R.scan(xs, prog, c, True{}, _), R.scan(xs, prog, c, False{}, b))
      %Equal.sym(R.Sc, R.scan(xs, prog, c, True{}, R.Sc{Nil{}, Some{best}, True{}}), R.Sc{Nil{}, Some{best}, True{}},
        stopped(xs, prog, c, Nil{}, Some{best})) : Stable(_, R.scan(xs, prog, c, False{}, b))
      no => Empty.absurd((&ts:List<&2, R.Th> -> {R.scan(xs, prog, c, False{}, b) == R.Sc{ts, None{}, False{}} : R.Sc} &
        {R.Sc{Nil{}, Some{best}, True{}} == R.scan(xs, prog, c, False{}, b) : R.Sc}), B.true_ne_false()(no))
    case More{+items, pa, pb}:
      %Equal.sym(R.Sc, a, R.Sc{items, None{}, False{}}, pa) : Stable(R.scan(xs, prog, c, True{}, _), R.scan(xs, prog, c, False{}, b))
      %Equal.sym(R.Sc, b, R.Sc{items, None{}, False{}}, pb) : Stable(R.scan(xs, prog, c, True{}, R.Sc{items, None{}, False{}}), R.scan(xs, prog, c, False{}, _))
      keep(items)

# The existence-only scan diverges from the ordered capture scan only on a hit.
def scan(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +items: List<&2, R.Th>) ->
    Stable(R.scan(xs, prog, c, True{}, R.Sc{items, None{}, False{}}), R.scan(xs, prog, c, False{}, R.Sc{items, None{}, False{}})):
  match xs:
    case Nil{}:
      _ => (items, ({==}, {==}))
    case Con{R.Th{+pc, +caps}, +rest}:
      +op = R.trie.at(R.Inst, prog, pc)
      next.scan(rest, prog, c, R.scan.inst(op, c, True{}, pc, caps, items, None{}), R.scan.inst(op, c, False{}, pc, caps, items, None{}),
        next.inst(op, c, pc, caps, items), +out => scan(rest, prog, c, out))

def refl(wb: Bool, +c: Maybe<&2, Char>) -> Search.SameContext(wb, c, c):
  match wb:
    case True{}:
      ({==}, {==})
    case False{}:
      {==}

def projected(+prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +k: U32, +p: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, tags: Search.ContextTags(wb, prog),
    ctx: Search.SameContext(wb, R.dk.prev(k), prev)) ->
    {R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), c) ==
      R.dt.of(R.scan(Search.closed(prog, fuel, p, prev, c, xs, init), prog, c, True{}, R.Sc{Nil{}, None{}, False{}})) : R.Dt}:
  +seed = {R.Cl{R.seed(None{}, xs, init), R.TTip{}, Nil{}} : R.Cl}
  +a = D.close.seeded(prog, fuel, p, k, c, xs, init)
  +b = Search.closed(prog, fuel, p, prev, c, xs, init)
  +d = R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), c)
  Equal.trans(R.Dt, d, R.dt.of(D.step.pike(prog, fuel, p, k, c, xs, init)), R.dt.of(R.scan(b, prog, c, True{}, R.Sc{Nil{}, None{}, False{}})),
    D.step.agrees(prog, fuel, p, k, c, xs, init),
    Equal.cong(List<&2, R.Th>, R.Dt, ts => R.dt.of(R.scan(ts, prog, c, True{}, R.Sc{Nil{}, None{}, False{}})), a, b,
      Search.close.with(fuel, wb, prog, p, R.dk.prev(k), prev, c, c, seed, tags, ctx, refl(wb, c))))

def Head(+xs: List<&2, U32>) -> Data:
  +Sigma<U32, pc => +Sigma<List<&2, U32>, rest => {xs == pc <> rest : List<&2, U32>}>>

def reverse.nonempty(xs: List<&2, R.Th>, +h: R.Th, +acc: List<&2, R.Th>) ->
    Head(R.vm.pcs(List.reverse.go(&2, R.Th, xs, h <> acc))):
  match xs:
    case Nil{}:
      R.Th{+pc, _} = h
      (pc, (R.vm.pcs(acc), {==}))
    case Con{x, t}:
      reverse.nonempty(t, x, h <> acc)

def which(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def nil.clash(+pc: U32, +rest: List<&2, U32>, h: {pc <> rest == Nil{} : List<&2, U32>}) -> Empty:
  %h : which(_)
  Unit{}

def reverse.clash(+x: R.Th, +t: List<&2, R.Th>, proof: Head(R.vm.pcs(List.reverse.go(&2, R.Th, t, [x]))),
    h: {R.vm.pcs(List.reverse.go(&2, R.Th, t, [x])) == Nil{} : List<&2, U32>}) -> Empty:
  (+pc, (+rest, exact)) = proof
  nil.clash(pc, rest, Equal.trans(List<&2, U32>, pc <> rest, R.vm.pcs(List.reverse.go(&2, R.Th, t, [x])), Nil{},
    Equal.sym(List<&2, U32>, R.vm.pcs(List.reverse.go(&2, R.Th, t, [x])), pc <> rest, exact), h))

def reverse.empty(xs: List<&2, R.Th>, h: {R.vm.pcs(List.reverse(&2, R.Th, xs)) == Nil{} : List<&2, U32>}) -> {xs == Nil{} : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Empty.absurd({x <> t == Nil{} : List<&2, R.Th>}, reverse.clash(x, t, reverse.nonempty(t, x, Nil{}), h))

def ordered(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +ts: List<&2, R.Th>) -> R.Sc:
  R.scan(ts, prog, c, False{}, R.Sc{Nil{}, None{}, False{}})

def Advanced(+sc: R.Sc, +dt: R.Dt) -> Type:
  &items:List<&2, R.Th> -> {sc == R.Sc{items, None{}, False{}} : R.Sc} &
    {R.dt.pcs(dt) == R.vm.pcs(List.reverse(&2, R.Th, items)) : List<&2, U32>}

def pack(+sc: R.Sc, +early: R.Sc, +dt: R.Dt, eq: {dt == R.dt.of(early) : R.Dt},
    shape: (&items:List<&2, R.Th> -> {sc == R.Sc{items, None{}, False{}} : R.Sc} & {early == sc : R.Sc})) -> Advanced(sc, dt):
  (+items, (+exact, same)) = shape
  pcs : {R.dt.pcs(dt) == R.vm.pcs(List.reverse(&2, R.Th, items)) : List<&2, U32>} = (
    %Equal.sym(R.Dt, dt, R.dt.of(early), eq) : {R.dt.pcs(_) == R.vm.pcs(List.reverse(&2, R.Th, items)) : List<&2, U32>}
    %Equal.sym(R.Sc, early, sc, same) : {R.dt.pcs(R.dt.of(_)) == R.vm.pcs(List.reverse(&2, R.Th, items)) : List<&2, U32>}
    %Equal.sym(R.Sc, sc, R.Sc{items, None{}, False{}}, exact) : {R.dt.pcs(R.dt.of(_)) == R.vm.pcs(List.reverse(&2, R.Th, items)) : List<&2, U32>}
    {==})
  (items, (exact, pcs))

def advance.with(+prog: R.Trie<R.Inst>, +c: Maybe<&2, Char>, +ts: List<&2, R.Th>, +dt: R.Dt,
    +eq: {dt == R.dt.of(R.scan(ts, prog, c, True{}, R.Sc{Nil{}, None{}, False{}})) : R.Dt},
    no: {R.dt.hit(dt) == False{} : Bool}) -> Advanced(ordered(prog, c, ts), dt):
  +early = R.scan(ts, prog, c, True{}, R.Sc{Nil{}, None{}, False{}})
  found : Stable(early, ordered(prog, c, ts)) = scan(ts, prog, c, Nil{})
  pack(ordered(prog, c, ts), early, dt, eq, found((%eq : {R.dt.hit(_) == False{} : Bool}; no)))

def reset.with(+sc: R.Sc, +dt: R.Dt, exact: Advanced(sc, dt), empty: {R.dt.pcs(dt) == Nil{} : List<&2, U32>}) ->
    {sc == R.Sc{Nil{}, None{}, False{}} : R.Sc}:
  (+items, (got, +pcs)) = exact
  %reverse.empty(items, (%pcs : {_ == Nil{} : List<&2, U32>}; empty)) :
    {sc == R.Sc{_, None{}, False{}} : R.Sc}
  got

# A nonaccepting real DFA edge preserves all ordered survivors. An empty
# destination means there is no pending capture or matched candidate to keep.
def round(+prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +k: U32, +p: U32, +prev: Maybe<&2, Char>, +c: Maybe<&2, Char>,
    +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, tags: Search.ContextTags(wb, prog),
    ctx: Search.SameContext(wb, R.dk.prev(k), prev),
    no: {R.dt.hit(R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), c)) == False{} : Bool}) ->
    Advanced(ordered(prog, c, Search.closed(prog, fuel, p, prev, c, xs, init)), R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), c)):
  advance.with(prog, c, Search.closed(prog, fuel, p, prev, c, xs, init), R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), c),
    projected(prog, fuel, wb, k, p, prev, c, xs, init, tags, ctx), no)

def retired(+prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +k: U32, +p: U32, +prev: Maybe<&2, Char>, +c: U32,
    +s: String, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, tags: Search.ContextTags(wb, prog),
    ctx: Search.SameContext(wb, R.dk.prev(k), prev),
    no: {R.dt.hit(R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}})) == False{} : Bool},
    empty: {R.dt.pcs(R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}})) == Nil{} : List<&2, U32>}) ->
    {Pike.ref(SCon{Chr{c}, s}, Pike.Runner{Pike.Engine{prog, fuel, init, False{}}, None{}, None{}, None{}}, p,
        R.Vm{Search.closed(prog, fuel, p, prev, Some{Chr{c}}, xs, init), None{}}) ==
      Pike.plain.seed(s, prog, fuel, init, False{}, (p + 1 : U32), Some{Chr{c}}) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  +e = {Pike.Engine{prog, fuel, init, False{}} : Pike.Engine}
  +r = {Pike.Runner{e, None{}, None{}, None{}} : Pike.Runner}
  +closed = Search.closed(prog, fuel, p, prev, Some{Chr{c}}, xs, init)
  +vm = {R.Vm{closed, None{}} : R.Vm}
  +sc = ordered(prog, Some{Chr{c}}, closed)
  +dt = R.dfa.go(prog, fuel, R.dk.key(k, R.vm.pcs(xs)), Some{Chr{c}})
  +j = (p + 1 : U32)
  -q = {Maybe<&2, List<&2, Maybe<&2, U32>>> : Type}
  Equal.trans(q, Pike.ref(SCon{Chr{c}, s}, r, p, vm), Pike.ref(s, r, j, Pike.next.vm(None{}, sc, e, j, c, s)),
    Pike.plain.seed(s, prog, fuel, init, False{}, j, Some{Chr{c}}),
    Pike.ref.next(s, c, e, None{}, None{}, None{}, p, vm, sc, {==}),
    Equal.cong(R.Sc, q, a => Pike.ref(s, r, j, Pike.next.vm(None{}, a, e, j, c, s)),
      sc, R.Sc{Nil{}, None{}, False{}}, reset.with(sc, dt, round(prog, fuel, wb, k, p, prev, Some{Chr{c}}, xs, init, tags, ctx, no), empty)))
