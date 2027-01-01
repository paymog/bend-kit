import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-drain-proof.bend as Drain
import ./closure-range-proof.bend as Range
import ./closure-coverage-proof.bend as C
import ./closure-expanded-proof.bend as Expand
import ./closure-reach-proof.bend as In
import ./closure-sound-proof.bend as Sound
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def initial(seeds: List<&2, U32>) -> G.Walk:
  G.Walk{seeds, R.TTip{}, Nil{}}

def Fuel(+ctx: C.Context) -> Nat:
  Nat.add(Nat.mul(3n, C.size(ctx)), 2n)

def walk(+ctx: C.Context, seeds: List<&2, U32>) -> G.Walk:
  G.run(Fuel(ctx), C.graph(ctx), initial(seeds))

def Done(+ctx: C.Context, seeds: List<&2, U32>) -> Data:
  {G.waiting(walk(ctx, seeds)) == Nil{} : List<&2, U32>}

def Reached(+ctx: C.Context, +seeds: List<&2, U32>, +p: U32) -> Data:
  +Sigma<Target.At(C.size(ctx), p), _ => C.Marked(p, walk(ctx, seeds))>

def reached.edge(+ctx: C.Context, +seeds: List<&2, U32>, +p: U32, +q: U32, +code: C.Bounded<C.instructions(ctx)>, live: Range.Live(seeds, C.size(ctx)),
    done: Done(ctx, seeds), from: Reached(ctx, seeds, p), +edge: Cover.In(q, G.succ(C.graph(ctx), p))) -> Reached(ctx, seeds, q):
  (+bound, marked) = from
  (Range.at(G.succ(C.graph(ctx), p), C.size(ctx), q, C.children.bounded(ctx, p, code, bound), edge),
   Expand.first(Fuel(ctx), Expand.Edge{q}, ctx, p, initial(seeds), code, bound, live, edge, {==}, done, marked))

def reached(route: Sound.Route, +ctx: C.Context, +seeds: List<&2, U32>, +q: U32, +code: C.Bounded<C.instructions(ctx)>,
    +live: Range.Live(seeds, C.size(ctx)), +done: Done(ctx, seeds), path: Sound.Path(route, C.graph(ctx), seeds, q)) -> Reached(ctx, seeds, q):
  match route:
    case Sound.Root{}:
      +root = path
      +bound = Range.at(seeds, C.size(ctx), q, live, root)
      (bound, C.includes(Fuel(ctx), ctx, q, initial(seeds), code, bound, live, Inr{root}, done))
    case Sound.Hop{+p, prefix}:
      (root, edge) = path
      reached.edge(ctx, seeds, p, q, code, live, done, reached(prefix, ctx, seeds, p, code, live, done, root), edge)

def reverse.head(+p: U32, +q: U32, +xs: List<&2, U32>, +acc: List<&2, U32>, side: {p == q : U32} | Cover.In(q, xs)) ->
    Cover.In(q, xs) | Cover.In(q, p <> acc):
  match side:
    case Inl{eq}:
      Inr{(%eq : Cover.In(_, p <> acc); Member.ref.head(p, acc))}
    case Inr{in_tail}:
      Inl{in_tail}

def reverse.next(+p: U32, +q: U32, +xs: List<&2, U32>, +acc: List<&2, U32>, proof: Cover.In(q, p <> xs) | Cover.In(q, acc)) ->
    Cover.In(q, xs) | Cover.In(q, p <> acc):
  match proof:
    case Inl{front}:
      reverse.head(p, q, xs, acc, In.split(U32.is_eq(p, q), p, q, xs, {==}, front))
    case Inr{back}:
      Inr{In.skip(p, q, acc, back)}

def reverse.end(+q: U32, +acc: List<&2, U32>, proof: Cover.In(q, Nil{}) | Cover.In(q, acc)) -> Cover.In(q, acc):
  match proof:
    case Inl{none}:
      Empty.absurd(Cover.In(q, acc), B.false_ne_true()(none))
    case Inr{has}:
      has

def reverse(xs: List<&2, U32>, +acc: List<&2, U32>, +q: U32, proof: Cover.In(q, xs) | Cover.In(q, acc)) ->
    Cover.In(q, List.reverse.go(&2, U32, xs, acc)):
  match xs:
    case Nil{}:
      reverse.end(q, acc, proof)
    case Con{+p, +t}:
      reverse(t, p <> acc, q, reverse.next(p, q, t, acc, proof))

def is.emitted(st: G.Walk, +q: U32, have: Cover.In(q, G.raw(st))) -> Cover.In(q, G.emitted(st)):
  match st:
    case G.Walk{_, _, out}:
      reverse(out, Nil{}, q, Inl{have})

def terminal.reached(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, +code: C.Bounded<C.instructions(ctx)>, live: Range.Live(seeds, C.size(ctx)),
    done: Done(ctx, seeds), proof: Reached(ctx, seeds, q), terminal: {G.emits(C.graph(ctx), q) == True{} : Bool}) ->
    Cover.In(q, G.emitted(walk(ctx, seeds))):
  (bound, marked) = proof
  is.emitted(walk(ctx, seeds), q, Expand.first(Fuel(ctx), Expand.Terminal{}, ctx, q, initial(seeds), code, bound,
    live, terminal, {==}, done, marked))

def complete.bounded(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, +code: C.Bounded<C.instructions(ctx)>, +live: Range.Live(seeds, C.size(ctx)),
    +done: Done(ctx, seeds), path: Sound.Reach(C.graph(ctx), seeds, q), terminal: {G.emits(C.graph(ctx), q) == True{} : Bool}) ->
    Cover.In(q, G.emitted(walk(ctx, seeds))):
  (route, proof) = path
  terminal.reached(ctx, seeds, q, code, live, done, reached(route, ctx, seeds, q, code, live, done, proof), terminal)

def complete(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, code: C.Code(ctx), live: Range.Live(seeds, C.size(ctx)),
    done: Done(ctx, seeds), path: Sound.Reach(C.graph(ctx), seeds, q), terminal: {G.emits(C.graph(ctx), q) == True{} : Bool}) ->
    Cover.In(q, G.emitted(walk(ctx, seeds))):
  complete.bounded(ctx, seeds, q, C.from.small(ctx, code), live, done, path, terminal)

def pc.list(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, has: Cover.In(q, G.emitted(walk(ctx, seeds)))) -> Sound.Reach(C.graph(ctx), seeds, q):
  +g = C.graph(ctx)
  Sound.at(G.emitted(walk(ctx, seeds)), g, seeds, q, has, Sound.emitted.seeded(Fuel(ctx), g, seeds))

def drained(+xs: List<&2, R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    fit: N.le(W.length(xs), 32n), edges: Target.Program(xs, 0n, W.length(xs)), valid: Drain.Live(seeds, W.length(xs)),
    budget: N.le(Drain.count(seeds), Nat.add(W.length(xs), 2n))) -> Done(C.Context{xs, prev, next}, R.vm.pcs(seeds)):
  G.drains(xs, 0, prev, next, seeds, fit, edges, valid, budget)

def runtime(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>) ->
    {G.emitted(walk(C.Context{xs, prev, next}, R.vm.pcs(seeds))) ==
      R.vm.pcs(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, R.Cl{seeds, R.TTip{}, Nil{}})) : List<&2, U32>}:
  G.closes(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next, R.Cl{seeds, R.TTip{}, Nil{}})

def one.drains.bounded(+ctx: C.Context, +pc: U32, +code: C.Bounded<C.instructions(ctx)>, bound: Target.At(C.size(ctx), pc)) -> Done(ctx, [pc]):
  C.Context{+xs, +prev, +next} = ctx
  +n = W.length(xs)
  G.drains.bounded(xs, 0, prev, next, [R.Th{pc, Nil{}}], n, N.le_refl(n), C.bounded.high(xs, code), C.bounded.targets(xs, code),
    (bound, Unit{}), N.le_trans(1n, 2n, Nat.add(n, 2n), {==}, N.le_add_left(2n, n)))

def one.drains(+ctx: C.Context, +pc: U32, code: C.Code(ctx), bound: Target.At(C.size(ctx), pc)) -> Done(ctx, [pc]):
  match ctx:
    case C.Context{+xs, +prev, +next}:
      (fit, edges) = code
      +n = W.length(xs)
      drained(xs, prev, next, [R.Th{pc, Nil{}}], fit, edges, (bound, Unit{}),
        N.le_trans(1n, 2n, Nat.add(n, 2n), {==}, N.le_add_left(2n, n)))

def Closed(+ctx: C.Context, seeds: List<&2, U32>, +q: U32) -> Data:
  Cover.In(q, G.emitted(walk(ctx, seeds)))

def Union(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32) -> Data:
  +Sigma<U32, p => +Sigma<Cover.In(p, seeds), _ => Closed(ctx, [p], q)>>

def from.source(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, +code: C.Code(ctx), live: Range.Live(seeds, C.size(ctx)),
    from: Sound.Source(C.graph(ctx), seeds, q), terminal: {G.emits(C.graph(ctx), q) == True{} : Bool}) -> Union(ctx, seeds, q):
  (+p, (+member, path)) = from
  +inrange = Range.at(seeds, C.size(ctx), p, live, member)
  (p, (member, complete(ctx, [p], q, code, (inrange, Unit{}), one.drains(ctx, p, code, inrange), path, terminal)))

def decompose(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, code: C.Code(ctx), live: Range.Live(seeds, C.size(ctx)),
    +found: Closed(ctx, seeds, q)) -> Union(ctx, seeds, q):
  +g = C.graph(ctx)
  from.source(ctx, seeds, q, code, live, Sound.source(g, seeds, q, pc.list(ctx, seeds, q, found)), Sound.emitted.terminal(Fuel(ctx), g, seeds, q, found))

def compose(+ctx: C.Context, +seeds: List<&2, U32>, +q: U32, code: C.Code(ctx), live: Range.Live(seeds, C.size(ctx)),
    done: Done(ctx, seeds), one: Union(ctx, seeds, q)) -> Closed(ctx, seeds, q):
  (+p, (member, +found)) = one
  +g = C.graph(ctx)
  complete(ctx, seeds, q, code, live, done, Sound.extend(g, seeds, p, q, pc.list(ctx, [p], q, found), member),
    Sound.emitted.terminal(Fuel(ctx), g, [p], q, found))

def Real(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32) -> Data:
  C.Context{+xs, prev, next} = ctx
  Cover.In(q, R.vm.pcs(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
    R.Cl{seeds, R.TTip{}, Nil{}})))

def to.graph(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, proof: Real(ctx, pos, seeds, q)) -> Closed(ctx, R.vm.pcs(seeds), q):
  match ctx:
    case C.Context{+xs, +prev, +next}:
      +re = R.vm.pcs(R.close(Nat.add(Nat.mul(3n, W.length(xs)), 2n), R.trie.from(R.Inst, xs, 0, R.TTip{}), pos, prev, next,
        R.Cl{seeds, R.TTip{}, Nil{}}))
      %Equal.sym(List<&2, U32>, G.emitted(walk(C.Context{xs, prev, next}, R.vm.pcs(seeds))), re, runtime(xs, pos, prev, next, seeds)) : Cover.In(q, _)
      proof

def from.graph(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, proof: Closed(ctx, R.vm.pcs(seeds), q)) -> Real(ctx, pos, seeds, q):
  match ctx:
    case C.Context{+xs, +prev, +next}:
      %runtime(xs, pos, prev, next, seeds) : Cover.In(q, _)
      proof

def RealUnion(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32) -> Data:
  +Sigma<U32, p => +Sigma<Cover.In(p, R.vm.pcs(seeds)), _ => Real(ctx, pos, [R.Th{p, Nil{}}], q)>>

def singleton.real(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, proof: Union(ctx, R.vm.pcs(seeds), q)) -> RealUnion(ctx, pos, seeds, q):
  (+p, (member, found)) = proof
  (p, (member, from.graph(ctx, pos, [R.Th{p, Nil{}}], q, found)))

def singleton.graph(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, proof: RealUnion(ctx, pos, seeds, q)) -> Union(ctx, R.vm.pcs(seeds), q):
  (+p, (member, found)) = proof
  (p, (member, to.graph(ctx, pos, [R.Th{p, Nil{}}], q, found)))

# The shipped multi-seed closure and union of shipped singleton closures
# visit precisely the same terminal PCs, independent of capture payloads.
def multi.to.single(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)),
    proof: Real(ctx, pos, seeds, q)) -> RealUnion(ctx, pos, seeds, q):
  singleton.real(ctx, pos, seeds, q,
    decompose(ctx, R.vm.pcs(seeds), q, code, Range.of.threads(seeds, C.size(ctx), live), to.graph(ctx, pos, seeds, q, proof)))

def multi.drains(+ctx: C.Context, +seeds: List<&2, R.Th>, code: C.Code(ctx), live: Drain.Live(seeds, C.size(ctx)),
    budget: N.le(Drain.count(seeds), Nat.add(C.size(ctx), 2n))) -> Done(ctx, R.vm.pcs(seeds)):
  match ctx:
    case C.Context{xs, prev, next}:
      (fit, edges) = code
      drained(xs, prev, next, seeds, fit, edges, live, budget)

def single.to.multi(+ctx: C.Context, +pos: U32, +seeds: List<&2, R.Th>, +q: U32, +code: C.Code(ctx), +live: Drain.Live(seeds, C.size(ctx)),
    budget: N.le(Drain.count(seeds), Nat.add(C.size(ctx), 2n)), proof: RealUnion(ctx, pos, seeds, q)) -> Real(ctx, pos, seeds, q):
  from.graph(ctx, pos, seeds, q, compose(ctx, R.vm.pcs(seeds), q, code, Range.of.threads(seeds, C.size(ctx), live),
    multi.drains(ctx, seeds, code, live, budget), singleton.graph(ctx, pos, seeds, q, proof)))
