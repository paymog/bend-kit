import Base
import ./regex.bend as R
import ./closure-coverage-proof.bend as C
import ./closure-drain-proof.bend as Drain
import ./closure-graph-proof.bend as G
import ./closure-observe-proof.bend as O
import ./bit-dfa-context-proof.bend as Dfa
import ./bit-seed-order-proof.bend as Order
import ./emit-target-proof.bend as Target
import ./closure-range-proof.bend as Range
import ./closure-sound-proof.bend as Sound
import ./closure-union-proof.bend as Union
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-search-proof.bend as Search
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Allows(+a: Bool, +b: Bool) -> Data:
  {(a || b) == b : Bool}

def reflex(b: Bool) -> Allows(b, b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Boundary(+a: Maybe<&2, Char>, +b: Maybe<&2, Char>) -> Data:
  Allows(Maybe.is_none(&2, Char, a), Maybe.is_none(&2, Char, b))

def assertion(tag: Nat, +k: U32, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    eq: {U32.to_nat(k) == tag : Nat}, small: N.lt(tag, 2n), prev: Boundary(a, b), next: Boundary(c, d)) ->
    Allows(R.assert.ok(k, a, c), R.assert.ok(k, b, d)):
  match tag:
    case 0n:
      %Equal.sym(U32, k, 0, L.u32_to_nat_inj(k, 0, eq)) : Allows(R.assert.ok(_, a, c), R.assert.ok(_, b, d))
      prev
    case 1n:
      %Equal.sym(U32, k, 1, L.u32_to_nat_inj(k, 1, eq)) : Allows(R.assert.ok(_, a, c), R.assert.ok(_, b, d))
      next
    case 2n+j:
      Empty.absurd(Allows(R.assert.ok(k, a, c), R.assert.ok(k, b, d)), N.lt_zero(j)(small))

def assert.edge(a: Bool, b: Bool, +p: U32, +q: U32, allow: Allows(a, b), hit: Cover.In(q, G.assertions(a, p))) -> Cover.In(q, G.assertions(b, p)):
  match a b:
    case True{} True{}:
      hit
    case True{} False{}:
      Empty.absurd(Cover.In(q, G.assertions(False{}, p)), B.true_ne_false()(allow))
    case False{} _:
      Empty.absurd(Cover.In(q, G.assertions(b, p)), B.false_ne_true()(hit))

def edge(op: Maybe<&2, R.Inst>, +p: U32, +q: U32, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    prev: Boundary(a, b), next: Boundary(c, d), tag: Search.TaggedWith(2n, op), have: Cover.In(q, G.edges(op, p, a, c))) -> Cover.In(q, G.edges(op, p, b, d)):
  match op:
    case Some{R.IAssert{+k}}:
      assert.edge(R.assert.ok(k, a, c), R.assert.ok(k, b, d), p, q, assertion(U32.to_nat(k), k, a, b, c, d, {==}, tag, prev, next), have)
    case Some{R.IJmp{_}}:
      have
    case Some{R.ISplit{_, _}}:
      have
    case Some{R.ISave{_}}:
      have
    case Some{R.ISet{_, _}}:
      have
    case Some{R.IMatch{}}:
      have
    case None{}:
      have

def path(route: Sound.Route, +prog: R.Trie<R.Inst>, +seeds: List<&2, U32>, +q: U32,
    +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    +prev: Boundary(a, b), +next: Boundary(c, d), +tags: Search.TagsWith(2n, prog), have: Sound.Path(route, G.Graph{prog, a, c}, seeds, q)) ->
    Sound.Path(route, G.Graph{prog, b, d}, seeds, q):
  match route:
    case Sound.Root{}:
      have
    case Sound.Hop{+p, prior}:
      (before, at) = have
      (path(prior, prog, seeds, p, a, b, c, d, prev, next, tags, before),
        edge(R.trie.at(R.Inst, prog, p), p, q, a, b, c, d, prev, next, Search.at.tagged(prog, 2n, p, tags), at))

def complete(+new: C.Context, +seeds: List<&2, R.Th>, +pc: U32, +q: O.Query,
    +code: C.Code(new), +budget: +Sigma<Drain.Live(seeds, C.size(new)), _ => N.le(Drain.count(seeds), Nat.add(C.size(new), 2n))>,
    proof: Sound.Reach(C.graph(new), R.vm.pcs(seeds), pc), terminal: {G.emits(C.graph(new), pc) == True{} : Bool},
    probe: {O.probe(q, O.prog(new), pc) == True{} : Bool}) -> O.AtClosure(new, 0, seeds, q):
  (live, enough) = budget
  +keys = R.vm.pcs(seeds)
  O.real.observe(new, 0, seeds, q, pc,
    Union.from.graph(new, 0, seeds, pc, Union.complete(new, keys, pc, code, Range.of.threads(seeds, C.size(new), live),
      Union.multi.drains(new, seeds, code, live, enough), proof, terminal)), probe)

def reach(+xs: List<&2, R.Inst>, +seeds: List<&2, U32>, +pc: U32, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    prev: Boundary(a, b), next: Boundary(c, d), tags: Search.TagsWith(2n, O.prog(C.Context{xs, a, c})),
    have: Sound.Reach(C.graph(C.Context{xs, a, c}), seeds, pc)) -> Sound.Reach(C.graph(C.Context{xs, b, d}), seeds, pc):
  (+route, before) = have
  (route, path(route, O.prog(C.Context{xs, a, c}), seeds, pc, a, b, c, d, prev, next, tags, before))

def witness(+xs: List<&2, R.Inst>, +seeds: List<&2, R.Th>, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    prev: Boundary(a, b), next: Boundary(c, d), tags: Search.TagsWith(2n, O.prog(C.Context{xs, a, c})),
    code: C.Code(C.Context{xs, a, c}), budget: +Sigma<Drain.Live(seeds, C.size(C.Context{xs, a, c})), _ => N.le(Drain.count(seeds), Nat.add(C.size(C.Context{xs, a, c}), 2n))>,
    +q: O.Query, w: O.Witness(O.pcs(C.Context{xs, a, c}, 0, seeds), O.prog(C.Context{xs, a, c}), q)) -> O.AtClosure(C.Context{xs, b, d}, 0, seeds, q):
  (+pc, (found, probe)) = w
  +old : C.Context = C.Context{xs, a, c}
  +new : C.Context = C.Context{xs, b, d}
  +keys = R.vm.pcs(seeds)
  +closed = Union.to.graph(old, 0, seeds, pc, found)
  complete(new, seeds, pc, q, code, budget,
    reach(xs, keys, pc, a, b, c, d, prev, next, tags, Union.pc.list(old, keys, pc, closed)),
    Sound.emitted.terminal(Union.Fuel(old), C.graph(old), keys, pc, closed), probe)

# Enabling a begin or end assertion cannot remove a reachable terminal PC.
def transfer(+xs: List<&2, R.Inst>, +seeds: List<&2, R.Th>, +a: Maybe<&2, Char>, +b: Maybe<&2, Char>, +c: Maybe<&2, Char>, +d: Maybe<&2, Char>,
    prev: Boundary(a, b), next: Boundary(c, d), tags: Search.TagsWith(2n, O.prog(C.Context{xs, a, c})),
    code: C.Code(C.Context{xs, a, c}), budget: +Sigma<Drain.Live(seeds, C.size(C.Context{xs, a, c})), _ => N.le(Drain.count(seeds), Nat.add(C.size(C.Context{xs, a, c}), 2n))>,
    +q: O.Query, yes: O.AtClosure(C.Context{xs, a, c}, 0, seeds, q)) -> O.AtClosure(C.Context{xs, b, d}, 0, seeds, q):
  +old : C.Context = C.Context{xs, a, c}
  witness(xs, seeds, a, b, c, d, prev, next, tags, code, budget, q, O.witness(O.pcs(old, 0, seeds), O.prog(old), q, yes))

def eof(+xs: List<&2, R.Inst>, +key: R.Sk, +c: U32, code: C.Code(C.Context{xs, None{}, None{}}),
    budget: Order.Budget(R.dk.ths(R.dk.pcs(key)), Dfa.size(xs)), tags: Search.TagsWith(2n, Dfa.program(xs)),
    yes: {R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, Some{Chr{c}})) == True{} : Bool}) ->
    {R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{})) == True{} : Bool}:
  +p = R.dk.prev(R.dk.kind(key))
  +end = R.dt.hit(R.dfa.go(Dfa.program(xs), Dfa.fuel(xs), key, None{}))
  +observed = O.observed(R.vm.pcs(Dfa.ready(xs, key, None{})), Dfa.program(xs), O.Accept{})
  %Equal.sym(Bool, end, observed, Dfa.hit(xs, key, None{})) : {_ == True{} : Bool}
  transfer(xs, R.dk.ths(R.dk.pcs(key)), p, p, Some{Chr{c}}, None{}, reflex(Maybe.is_none(&2, Char, p)), {==}, tags, code, budget, O.Accept{},
    (%Dfa.hit(xs, key, Some{Chr{c}}) : {_ == True{} : Bool}; yes))

def begin(+xs: List<&2, R.Inst>, +code: C.Code(C.Context{xs, None{}, None{}}), zero: Target.At(Dfa.size(xs), 0),
    +tags: Search.TagsWith(2n, Dfa.program(xs)), yes: {R.Ew.hit(R.eps(Dfa.fuel(xs), Dfa.program(xs), 0, False{}, False{})) == True{} : Bool}) ->
    {R.Ew.hit(R.eps(Dfa.fuel(xs), Dfa.program(xs), 0, True{}, False{})) == True{} : Bool}:
  +c : Maybe<&2, Char> = Some{Chr{0}}
  +here : C.Context = C.Context{xs, c, c}
  +first : C.Context = C.Context{xs, None{}, c}
  +seeds : List<&2, R.Th> = [R.Th{0, Nil{}}]
  +q : O.Query = O.Accept{}
  %Equal.sym(Bool, O.read(q, O.row(first, 0)), O.observed(O.pcs(first, 0, seeds), Dfa.program(xs), q),
    O.row.agrees(first, 0, 0, q, Unit{}, tags)) : {_ == True{} : Bool}
  transfer(xs, seeds, c, None{}, c, c, {==}, {==}, tags, code, Order.initial.budget(Dfa.size(xs), zero), q,
    (%O.row.agrees(here, 0, 0, q, Unit{}, tags) : {_ == True{} : Bool}; yes))
