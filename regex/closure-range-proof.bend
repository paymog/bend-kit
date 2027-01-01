import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./regex.bend as R
import ./closure-drain-proof.bend as Drain
import ./closure-graph-proof.bend as G
import ./emit-target-proof.bend as Target
import ./dfa-lead-closure-proof.bend as Cover
import ./closure-reach-proof.bend as In
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Live(xs: List<&2, U32>, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{q, tail}:
      +Sigma<Target.At(n, q), _ => Live(tail, n)>

def of.threads(+xs: List<&2, R.Th>, +n: Nat, valid: Drain.Live(xs, n)) -> Live(R.vm.pcs(xs), n):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{_, _}, tail}:
      (first, rest) = valid
      (first, of.threads(tail, n, rest))

def append(xs: List<&2, U32>, +ys: List<&2, U32>, +n: Nat, a: Live(xs, n), b: Live(ys, n)) -> Live(List.append(&2, U32, xs, ys), n):
  match xs:
    case Nil{}:
      b
    case Con{_, tail}:
      (first, rest) = a
      (first, append(tail, ys, n, rest, b))

def at.side(+p: U32, +q: U32, +tail: List<&2, U32>, +n: Nat, side: {p == q : U32} | Cover.In(q, tail),
    bound: Target.At(n, p), next: Cover.In(q, tail) -> Target.At(n, q)) -> Target.At(n, q):
  match side:
    case Inl{eq}:
      %eq : Target.At(n, _)
      bound
    case Inr{in_tail}:
      next(in_tail)

def at(xs: List<&2, U32>, +n: Nat, +q: U32, valid: Live(xs, n), member: Cover.In(q, xs)) -> Target.At(n, q):
  match xs:
    case Nil{}:
      Empty.absurd(Target.At(n, q), B.false_ne_true()(member))
    case Con{+p, +tail}:
      (first, rest) = valid
      at.side(p, q, tail, n, In.split(U32.is_eq(p, q), p, q, tail, {==}, member), first, has => at(tail, n, q, rest, has))

def assert(ok: Bool, +pc: U32, +n: Nat, valid: Target.At(n, (pc + 1 : U32))) -> Live(G.assertions(ok, pc), n):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (valid, Unit{})

def inc.bounded(+pc: U32, +n: Nat, cap: N.lt(n, L.pow2(32n)), +valid: N.lt(1n+U32.to_nat(pc), n)) -> Target.At(n, (pc + 1 : U32)):
  Target.below((pc + 1 : U32), 1n+U32.to_nat(pc), n, Target.inc.bounded(pc, U32.to_nat(pc), n, {==}, valid, cap), valid)

def inc(+pc: U32, +n: Nat, cap: N.le(n, 32n), valid: N.lt(1n+U32.to_nat(pc), n)) -> Target.At(n, (pc + 1 : U32)):
  inc.bounded(pc, n, N.lt_of_le_of_lt(n, 32n, L.pow2(32n), cap, {==}), valid)

def edges.bounded(+op: Maybe<&2, R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +n: Nat, cap: N.lt(n, L.pow2(32n)), valid: Target.Lookup(op, U32.to_nat(pc), n)) -> Live(G.edges(op, pc, prev, next), n):
  match op:
    case None{}:
      Unit{}
    case Some{R.ISet{_, _}}:
      Unit{}
    case Some{R.IMatch{}}:
      Unit{}
    case Some{R.IJmp{_}}:
      (valid, Unit{})
    case Some{R.ISplit{_, _}}:
      (a, b) = valid
      (a, (b, Unit{}))
    case Some{R.ISave{_}}:
      (inc.bounded(pc, n, cap, valid), Unit{})
    case Some{R.IAssert{k}}:
      assert(R.assert.ok(k, prev, next), pc, n, inc.bounded(pc, n, cap, valid))

def edges(+op: Maybe<&2, R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +n: Nat, cap: N.le(n, 32n), valid: Target.Lookup(op, U32.to_nat(pc), n)) -> Live(G.edges(op, pc, prev, next), n):
  edges.bounded(op, pc, prev, next, n, N.lt_of_le_of_lt(n, 32n, L.pow2(32n), cap, {==}), valid)

def visit.bounded(hit: Bool, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +pc: U32,
    +todo: List<&2, U32>, +seen: R.Trie<Unit>, +out: List<&2, U32>, +n: Nat, cap: N.lt(n, L.pow2(32n)),
    valid: Target.Lookup(R.trie.at(R.Inst, prog, pc), U32.to_nat(pc), n), tail: Live(todo, n)) ->
    Live(G.waiting(G.visit(hit, G.Graph{prog, prev, next}, pc, todo, seen, out)), n):
  match hit:
    case True{}:
      tail
    case False{}:
      +op = R.trie.at(R.Inst, prog, pc)
      append(G.edges(op, pc, prev, next), todo, n, edges.bounded(op, pc, prev, next, n, cap, valid), tail)

def visit(hit: Bool, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +pc: U32,
    +todo: List<&2, U32>, +seen: R.Trie<Unit>, +out: List<&2, U32>, +n: Nat, cap: N.le(n, 32n),
    valid: Target.Lookup(R.trie.at(R.Inst, prog, pc), U32.to_nat(pc), n), tail: Live(todo, n)) ->
    Live(G.waiting(G.visit(hit, G.Graph{prog, prev, next}, pc, todo, seen, out)), n):
  visit.bounded(hit, prog, prev, next, pc, todo, seen, out, n, N.lt_of_le_of_lt(n, 32n, L.pow2(32n), cap, {==}), valid, tail)
