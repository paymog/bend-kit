import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-range-proof.bend as Range
import ./closure-coverage-proof.bend as C
import ./closure-budget-proof.bend as Budget
import ./closure-union-proof.bend as Union
import ./closure-drain-proof.bend as Drain
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/nat.bend as N

def len(xs: List<&2, U32>) -> Nat:
  List.length(&2, U32, xs)

def credit(+ctx: C.Context, +st: G.Walk) -> Nat:
  Nat.add(len(G.raw(st)), Budget.free(C.size(ctx), C.seen(st)))

def output.grows(flag: Bool, +p: U32, +out: List<&2, U32>) -> N.le(len(G.emit(flag, p, out)), 1n+len(out)):
  match flag:
    case True{}:
      N.le_refl(1n+len(out))
    case False{}:
      N.le_of_lt(len(out), 1n+len(out), N.lt_succ_self(len(out)))

def cheaper(+flag: Bool, +p: U32, +out: List<&2, U32>, +before: Nat, +after: Nat, delta: {before == 1n+after : Nat}) ->
    N.le(Nat.add(len(G.emit(flag, p, out)), after), Nat.add(len(out), before)):
  %Equal.sym(Nat, before, 1n+after, delta) : N.le(Nat.add(len(G.emit(flag, p, out)), after), Nat.add(len(out), _))
  %Equal.sym(Nat, Nat.add(len(out), 1n+after), 1n+Nat.add(len(out), after), N.add_succ(len(out), after)) :
    N.le(Nat.add(len(G.emit(flag, p, out)), after), _)
  N.add_le_add_right(len(G.emit(flag, p, out)), 1n+len(out), after, output.grows(flag, p, out))

def spend(+xs: List<&2, R.Inst>, +p: U32, +past: R.Trie<Unit>, +bound: Target.At(W.length(xs), p), code: C.Bounded<xs>,
    fresh: {Budget.marked(past, p) == False{} : Bool}) ->
    {Budget.free(W.length(xs), past) == 1n+Budget.free(W.length(xs), R.trie.set(Unit, past, p, Unit{})) : Nat}:
  +n = W.length(xs)
  +k = Budget.free(n, R.trie.set(Unit, past, p, Unit{}))
  Equal.trans(Nat, Budget.free(n, past), Budget.bump(Nat.is_lt(U32.to_nat(p), n), k), 1n+k,
    Budget.visit.bounded(n, past, p, n, N.le_refl(n), bound, C.bounded.high(xs, code), fresh),
    Equal.cong(Bool, Nat, b => Budget.bump(b, k), Nat.is_lt(U32.to_nat(p), n), True{}, bound))

def fresh.credit(ctx: C.Context, +p: U32, +past: R.Trie<Unit>, +out: List<&2, U32>, bound: Target.At(C.size(ctx), p), code: C.Bounded<C.instructions(ctx)>,
    fresh: {Budget.marked(past, p) == False{} : Bool}) ->
    N.le(Nat.add(len(G.emit(G.emits(C.graph(ctx), p), p, out)), Budget.free(C.size(ctx), R.trie.set(Unit, past, p, Unit{}))),
      Nat.add(len(out), Budget.free(C.size(ctx), past))):
  C.Context{+xs, +prev, +next} = ctx
  +n = W.length(xs)
  +g : G.Graph = G.Graph{R.trie.from(R.Inst, xs, 0, R.TTip{}), prev, next}
  cheaper(G.emits(g, p), p, out, Budget.free(n, past), Budget.free(n, R.trie.set(Unit, past, p, Unit{})), spend(xs, p, past, bound, code, fresh))

def step(hit: Bool, +ctx: C.Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    code: C.Bounded<C.instructions(ctx)>, bound: Target.At(C.size(ctx), p), exact: {Budget.marked(past, p) == hit : Bool}) ->
    N.le(credit(ctx, G.visit(hit, C.graph(ctx), p, todo, past, out)), credit(ctx, G.Walk{p <> todo, past, out})):
  match hit:
    case True{}:
      N.le_refl(Nat.add(len(out), Budget.free(C.size(ctx), past)))
    case False{}:
      +g = C.graph(ctx)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out),
        G.Walk{List.append(&2, U32, G.succ(g, p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(g, p), p, out)},
        C.fresh.visit(ctx, p, todo, past, out)) : N.le(credit(ctx, _), credit(ctx, G.Walk{p <> todo, past, out}))
      fresh.credit(ctx, p, past, out, bound, code, exact)

def run(fuel: Nat, +ctx: C.Context, +st: G.Walk, +code: C.Bounded<C.instructions(ctx)>, valid: Range.Live(G.waiting(st), C.size(ctx))) ->
    N.le(credit(ctx, G.run(fuel, C.graph(ctx), st)), credit(ctx, st)):
  match fuel st:
    case 0n +init:
      N.le_refl(credit(ctx, init))
    case 1n+ +unused G.Walk{Nil{}, +seen, +out}:
      N.le_refl(credit(ctx, G.Walk{Nil{}, seen, out}))
    case 1n+f G.Walk{Con{+p, +todo}, +seen, +out}:
      (+head, tail) = valid
      +hit = Budget.marked(seen, p)
      +next = G.visit(hit, C.graph(ctx), p, todo, seen, out)
      N.le_trans(credit(ctx, G.run(f, C.graph(ctx), next)), credit(ctx, next), credit(ctx, G.Walk{p <> todo, seen, out}),
        run(f, ctx, next, code, C.valid.bounded(hit, ctx, p, todo, seen, out, code, head, tail)), step(hit, ctx, p, todo, seen, out, code, head, {==}))

def bound(+fuel: Nat, +ctx: C.Context, +seeds: List<&2, U32>, code: C.Bounded<C.instructions(ctx)>, valid: Range.Live(seeds, C.size(ctx))) ->
    N.le(len(G.raw(G.run(fuel, C.graph(ctx), Union.initial(seeds)))), C.size(ctx)):
  +n = C.size(ctx)
  +start = Union.initial(seeds)
  +end = G.run(fuel, C.graph(ctx), start)
  +limit = N.le_trans(len(G.raw(end)), credit(ctx, end), credit(ctx, start),
    N.le_add_right(len(G.raw(end)), Budget.free(n, C.seen(end))), run(fuel, ctx, start, code, valid))
  %Budget.initial(n) : N.le(len(G.raw(end)), _)
  limit

def reverse.len(xs: List<&2, U32>, +acc: List<&2, U32>) ->
    {len(List.reverse.go(&2, U32, xs, acc)) == Nat.add(len(xs), len(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+p, +tail}:
      Equal.trans(Nat, len(List.reverse.go(&2, U32, tail, p <> acc)), Nat.add(len(tail), 1n+len(acc)),
        1n+Nat.add(len(tail), len(acc)), reverse.len(tail, p <> acc), N.add_succ(len(tail), len(acc)))

def emitted.len(st: G.Walk) -> {len(G.emitted(st)) == len(G.raw(st)) : Nat}:
  match st:
    case G.Walk{_, _, +out}:
      Equal.trans(Nat, len(List.reverse(&2, U32, out)), Nat.add(len(out), 0n), len(out), reverse.len(out, Nil{}), N.add_zero(len(out)))

def pc.len(+xs: List<&2, R.Th>) -> {len(R.vm.pcs(xs)) == Drain.count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{_, _}, +tail}:
      Equal.cong(Nat, Nat, k => 1n+k, len(R.vm.pcs(tail)), Drain.count(tail), pc.len(tail))

def closed.bounded(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    code: C.Bounded<xs>, valid: Drain.Live(seeds, W.length(xs))) ->
    N.le(Drain.count(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
      R.Cl{seeds, R.TTip{}, Nil{}})), W.length(xs)):
  +ctx : C.Context = C.Context{xs, prev, next}
  +pcs = R.vm.pcs(seeds)
  +out = R.close(Union.Fuel(ctx), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, R.Cl{seeds, R.TTip{}, Nil{}})
  %pc.len(out) : N.le(_, W.length(xs))
  %Union.runtime(xs, pos, prev, next, seeds) : N.le(len(_), W.length(xs))
  %Equal.sym(Nat, len(G.emitted(Union.walk(ctx, pcs))), len(G.raw(Union.walk(ctx, pcs))), emitted.len(Union.walk(ctx, pcs))) :
    N.le(_, W.length(xs))
  bound(Union.Fuel(ctx), ctx, pcs, code, Range.of.threads(seeds, W.length(xs), valid))

def closed(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    code: C.Code(C.Context{xs, prev, next}), valid: Drain.Live(seeds, W.length(xs))) ->
    N.le(Drain.count(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
      R.Cl{seeds, R.TTip{}, Nil{}})), W.length(xs)):
  (fit, edges) = code
  closed.bounded(xs, pos, prev, next, seeds, C.bounded.small(xs, fit, edges), valid)
