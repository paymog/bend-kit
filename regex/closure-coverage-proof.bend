import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-range-proof.bend as Range
import ./closure-budget-proof.bend as Budget
import ./closure-reach-proof.bend as In
import ./dfa-lead-closure-proof.bend as Cover
import ./emit-width-proof.bend as W
import ./emit-target-proof.bend as Target
import ../bytes/decimal-proof.bend as Word
import ./trie-from-proof.bend as Trie
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

type Context is Data:
  Context{insts: List<&2, R.Inst>, prev: Maybe<&2, Char>, next: Maybe<&2, Char>}

def graph(ctx: Context) -> G.Graph:
  Context{xs, prev, next} = ctx
  G.Graph{R.trie.from(R.Inst, xs, 0, R.TTip{}), prev, next}

def instructions(ctx: Context) -> List<&2, R.Inst>:
  Context{xs, _, _} = ctx
  xs

def size(ctx: Context) -> Nat:
  W.length(instructions(ctx))

def Code(ctx: Context) -> Data:
  Context{+xs, _, _} = ctx
  +Sigma<N.le(W.length(xs), 32n), _ => Target.Program(xs, 0n, W.length(xs))>

# The Pike VM uses word-sized addresses even when its DFA is unavailable.
type Bounded<-xs: List<&2, R.Inst>> is Data:
  Bounded{high: N.le(W.length(xs), U32.to_nat(4294967295)), targets: Target.Program(xs, 0n, W.length(xs))}

def bounded.high(+xs: List<&2, R.Inst>, bound: Bounded<xs>) -> N.le(W.length(xs), U32.to_nat(4294967295)):
  Bounded{high, _} = bound
  high

def bounded.room(+xs: List<&2, R.Inst>, bound: Bounded<xs>) -> N.lt(W.length(xs), L.pow2(32n)):
  Trie.room(W.length(xs), bounded.high(xs, bound))

def bounded.small(+xs: List<&2, R.Inst>, fit: N.le(W.length(xs), 32n), program: Target.Program(xs, 0n, W.length(xs))) -> Bounded<xs>:
  Bounded{N.le_trans(W.length(xs), 32n, U32.to_nat(4294967295), fit, {==}), program}

def bounded.targets(+xs: List<&2, R.Inst>, bound: Bounded<xs>) -> Target.Program(xs, 0n, W.length(xs)):
  Bounded{_, targets} = bound
  targets

def bounded.lookup(+xs: List<&2, R.Inst>, +pc: U32, +bound: Bounded<xs>, live: Target.At(W.length(xs), pc)) ->
    Target.Lookup(R.trie.at(R.Inst, R.trie.from(R.Inst, xs, 0, R.TTip{}), pc), U32.to_nat(pc), W.length(xs)):
  +n = W.length(xs)
  Target.trie.bounded(xs, pc, n, N.le_refl(n), bounded.high(xs, bound), live, bounded.targets(xs, bound))

def from.small(+ctx: Context, code: Code(ctx)) -> Bounded<instructions(ctx)>:
  Context{+xs, _, _} = ctx
  (fit, edges) = code
  bounded.small(xs, fit, edges)

def children.bounded(+ctx: Context, +p: U32, +code: Bounded<instructions(ctx)>, bound: Target.At(size(ctx), p)) ->
    Range.Live(G.succ(graph(ctx), p), size(ctx)):
  Context{+xs, +prev, +next} = ctx
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  Range.edges.bounded(R.trie.at(R.Inst, prog, p), p, prev, next, W.length(xs), bounded.room(xs, code), bounded.lookup(xs, p, code, bound))

def mark(+ctx: Context, +past: R.Trie<Unit>, +p: U32, +q: U32, +same: Bool, code: Bounded<instructions(ctx)>,
    within: Target.At(size(ctx), p), there: Target.At(size(ctx), q), exact: {U32.is_eq(p, q) == same : Bool}) ->
    {Budget.marked(R.trie.set(Unit, past, p, Unit{}), q) == Bool.or(same, Budget.marked(past, q)) : Bool}:
  Context{+xs, _, _} = ctx
  Budget.mark.bounded(past, p, q, same, W.length(xs), within, there, bounded.high(xs, code), exact)

def valid.bounded(hit: Bool, +ctx: Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    +code: Bounded<instructions(ctx)>, bound: Target.At(size(ctx), p), valid: Range.Live(todo, size(ctx))) ->
    Range.Live(G.waiting(G.visit(hit, graph(ctx), p, todo, past, out)), size(ctx)):
  match hit ctx:
    case True{} Context{_, _, _}:
      valid
    case False{} Context{+xs, +prev, +next}:
      Range.visit.bounded(False{}, R.trie.from(R.Inst, xs, 0, R.TTip{}), prev, next, p, todo, past, out, W.length(xs),
        bounded.room(xs, code), bounded.lookup(xs, p, code, bound), valid)

def cap(ctx: Context, code: Code(ctx)) -> N.le(size(ctx), 32n):
  match ctx:
    case Context{_, _, _}:
      (fit, _) = code
      fit

def small(+ctx: Context, +pc: U32, bound: Target.At(size(ctx), pc), code: Code(ctx)) -> N.lt(U32.to_nat(pc), 32n):
  N.lt_of_lt_of_le(U32.to_nat(pc), size(ctx), 32n, bound, cap(ctx, code))

def seen(st: G.Walk) -> R.Trie<Unit>:
  G.Walk{_, past, _} = st
  past

def Marked(+q: U32, st: G.Walk) -> Data:
  {Budget.marked(seen(st), q) == True{} : Bool}

def Ahead(+q: U32, +st: G.Walk) -> Type:
  Marked(q, st) | Cover.In(q, G.waiting(st))

def valid.visit(hit: Bool, +ctx: Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    code: Code(ctx), bound: Target.At(size(ctx), p), valid: Range.Live(todo, size(ctx))) ->
    Range.Live(G.waiting(G.visit(hit, graph(ctx), p, todo, past, out)), size(ctx)):
  match ctx:
    case Context{+xs, prev, next}:
      (+fit, program) = code
      +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
      Range.visit(hit, prog, prev, next, p, todo, past, out, W.length(xs), fit, Target.trie(xs, p, fit, bound, program), valid)

def children(+ctx: Context, +p: U32, code: Code(ctx), bound: Target.At(size(ctx), p)) -> Range.Live(G.succ(graph(ctx), p), size(ctx)):
  match ctx:
    case Context{+xs, +prev, +next}:
      (+fit, program) = code
      +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
      Range.edges(R.trie.at(R.Inst, prog, p), p, prev, next, W.length(xs), fit, Target.trie(xs, p, fit, bound, program))

def fresh.visit(+ctx: Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>) ->
    {G.visit(False{}, graph(ctx), p, todo, past, out) ==
      G.Walk{List.append(&2, U32, G.succ(graph(ctx), p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(graph(ctx), p), p, out)} : G.Walk}:
  match ctx:
    case Context{_, _, _}:
      {==}

def touched(+ctx: Context, +past: R.Trie<Unit>, +p: U32, code: Bounded<instructions(ctx)>, +fit: Target.At(size(ctx), p)) ->
    {Budget.marked(R.trie.set(Unit, past, p, Unit{}), p) == True{} : Bool}:
  mark(ctx, past, p, p, True{}, code, fit, fit, Word.eq_refl(p))

def or.yes(b: Bool, +x: Bool, h: {x == True{} : Bool}) -> {Bool.or(b, x) == True{} : Bool}:
  match b:
    case False{}:
      h
    case True{}:
      {==}

def retains(+ctx: Context, +past: R.Trie<Unit>, +p: U32, +q: U32, code: Bounded<instructions(ctx)>,
    pcap: Target.At(size(ctx), p), qcap: Target.At(size(ctx), q),
    kept: {Budget.marked(past, q) == True{} : Bool}) -> {Budget.marked(R.trie.set(Unit, past, p, Unit{}), q) == True{} : Bool}:
  +same = U32.is_eq(p, q)
  +old = Budget.marked(past, q)
  Equal.trans(Bool, Budget.marked(R.trie.set(Unit, past, p, Unit{}), q), Bool.or(same, old), True{},
    mark(ctx, past, p, q, same, code, pcap, qcap, {==}), or.yes(same, old, kept))

def old.head(+p: U32, +q: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    side: {p == q : U32} | Cover.In(q, todo), hit: {Budget.marked(past, p) == True{} : Bool}) -> Ahead(q, G.Walk{todo, past, out}):
  match side:
    case Inl{eq}:
      Inl{(%eq : {Budget.marked(past, _) == True{} : Bool}; hit)}
    case Inr{has}:
      Inr{has}

def new.head(+ctx: Context, +p: U32, +q: U32, +todo: List<&2, U32>, +kids: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    side: {p == q : U32} | Cover.In(q, todo), code: Bounded<instructions(ctx)>, pcap: Target.At(size(ctx), p)) ->
    Ahead(q, G.Walk{List.append(&2, U32, kids, todo), R.trie.set(Unit, past, p, Unit{}), out}):
  match side:
    case Inl{eq}:
      Inl{(%eq : {Budget.marked(R.trie.set(Unit, past, p, Unit{}), _) == True{} : Bool}; touched(ctx, past, p, code, pcap))}
    case Inr{has}:
      Inr{In.right(kids, todo, q, has)}

def advance(hit: Bool, +ctx: Context, +p: U32, +q: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    code: Bounded<instructions(ctx)>, pcap: Target.At(size(ctx), p), qcap: Target.At(size(ctx), q), input: Ahead(q, G.Walk{p <> todo, past, out}),
    hit_eq: {Budget.marked(past, p) == hit : Bool}) -> Ahead(q, G.visit(hit, graph(ctx), p, todo, past, out)):
  match hit input:
    case True{} Inl{have}:
      Inl{have}
    case True{} Inr{queued}:
      old.head(p, q, todo, past, out, In.split(U32.is_eq(p, q), p, q, todo, {==}, queued), hit_eq)
    case False{} Inl{have}:
      %Equal.sym(G.Walk, G.visit(False{}, graph(ctx), p, todo, past, out),
        G.Walk{List.append(&2, U32, G.succ(graph(ctx), p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(graph(ctx), p), p, out)},
        fresh.visit(ctx, p, todo, past, out)) : Ahead(q, _)
      Inl{retains(ctx, past, p, q, code, pcap, qcap, have)}
    case False{} Inr{queued}:
      +g = graph(ctx)
      +kids = G.succ(g, p)
      +emitted = G.emit(G.emits(g, p), p, out)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out),
        G.Walk{List.append(&2, U32, kids, todo), R.trie.set(Unit, past, p, Unit{}), emitted}, fresh.visit(ctx, p, todo, past, out)) : Ahead(q, _)
      new.head(ctx, p, q, todo, kids, past, emitted, In.split(U32.is_eq(p, q), p, q, todo, {==}, queued), code, pcap)

def at.end(+q: U32, +st: G.Walk, pending: {G.waiting(st) == Nil{} : List<&2, U32>}, have: Ahead(q, st)) -> Marked(q, st):
  match have:
    case Inl{found}:
      found
    case Inr{left}:
      Empty.absurd(Marked(q, st), B.false_ne_true()((%pending : Cover.In(q, _); left)))

def includes(fuel: Nat, +ctx: Context, +q: U32, +st: G.Walk, +code: Bounded<instructions(ctx)>, +qcap: Target.At(size(ctx), q),
    live: Range.Live(G.waiting(st), size(ctx)), have: Ahead(q, st), done: {G.waiting(G.run(fuel, graph(ctx), st)) == Nil{} : List<&2, U32>}) ->
    Marked(q, G.run(fuel, graph(ctx), st)):
  match fuel st:
    case 0n G.Walk{+todo, +past, +out}:
      at.end(q, G.Walk{todo, past, out}, done, have)
    case 1n+_ G.Walk{Nil{}, +past, +out}:
      at.end(q, G.Walk{Nil{}, past, out}, {==}, have)
    case 1n+f G.Walk{Con{+p, +todo}, +past, +out}:
      (+first, rest) = live
      +hit = Budget.marked(past, p)
      includes(f, ctx, q, G.visit(hit, graph(ctx), p, todo, past, out), code, qcap,
        valid.bounded(hit, ctx, p, todo, past, out, code, first, rest), advance(hit, ctx, p, q, todo, past, out, code, first, qcap, have, {==}), done)
