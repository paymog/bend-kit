import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./closure-range-proof.bend as Range
import ./closure-budget-proof.bend as Budget
import ./closure-coverage-proof.bend as C
import ./closure-reach-proof.bend as In
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./emit-target-proof.bend as Target
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def add.out(flag: Bool, +p: U32, +q: U32, +out: List<&2, U32>, have: Cover.In(q, out)) -> Cover.In(q, G.emit(flag, p, out)):
  match flag:
    case False{}:
      have
    case True{}:
      In.skip(p, q, out, have)

def visit.out(hit: Bool, +ctx: C.Context, +p: U32, +q: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    have: Cover.In(q, out)) -> Cover.In(q, G.raw(G.visit(hit, C.graph(ctx), p, todo, past, out))):
  match hit:
    case True{}:
      have
    case False{}:
      +g = C.graph(ctx)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out),
        G.Walk{List.append(&2, U32, G.succ(g, p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(g, p), p, out)},
        C.fresh.visit(ctx, p, todo, past, out)) : Cover.In(q, G.raw(_))
      add.out(G.emits(g, p), p, q, out, have)

def keeps.out(fuel: Nat, +ctx: C.Context, +q: U32, +st: G.Walk, have: Cover.In(q, G.raw(st))) -> Cover.In(q, G.raw(G.run(fuel, C.graph(ctx), st))):
  match fuel st:
    case 0n _:
      have
    case 1n+_ G.Walk{Nil{}, _, _}:
      have
    case 1n+f G.Walk{Con{+p, +todo}, +past, +out}:
      +hit = Budget.marked(past, p)
      keeps.out(f, ctx, q, G.visit(hit, C.graph(ctx), p, todo, past, out), visit.out(hit, ctx, p, q, todo, past, out, have))

type Goal is Data:
  Edge{target: U32}
  Terminal{}

def Ask(goal: Goal, +g: G.Graph, +p: U32) -> Data:
  match goal:
    case Edge{q}:
      Cover.In(q, G.succ(g, p))
    case Terminal{}:
      {G.emits(g, p) == True{} : Bool}

def Report(goal: Goal, +p: U32, +st: G.Walk) -> Data:
  match goal:
    case Edge{q}:
      C.Marked(q, st)
    case Terminal{}:
      Cover.In(p, G.raw(st))

def emit.head(flag: Bool, +p: U32, +out: List<&2, U32>, yes: {flag == True{} : Bool}) -> Cover.In(p, G.emit(flag, p, out)):
  match flag:
    case True{}:
      Member.ref.head(p, out)
    case False{}:
      Empty.absurd(Cover.In(p, out), B.false_ne_true()(yes))

def started(goal: Goal, +fuel: Nat, +ctx: C.Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    +code: C.Bounded<C.instructions(ctx)>, +valid: Range.Live(G.waiting(G.visit(False{}, C.graph(ctx), p, todo, past, out)), C.size(ctx)),
    ask: Ask(goal, C.graph(ctx), p), done: {G.waiting(G.run(fuel, C.graph(ctx), G.visit(False{}, C.graph(ctx), p, todo, past, out))) == Nil{} : List<&2, U32>}) ->
    Report(goal, p, G.run(fuel, C.graph(ctx), G.visit(False{}, C.graph(ctx), p, todo, past, out))):
  match goal:
    case Edge{+q}:
      +g = C.graph(ctx)
      +kids = G.succ(g, p)
      +st : G.Walk = G.Walk{List.append(&2, U32, kids, todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(g, p), p, out)}
      +eq = C.fresh.visit(ctx, p, todo, past, out)
      +live : Range.Live(G.waiting(st), C.size(ctx)) = (%eq : Range.Live(G.waiting(_), C.size(ctx)); valid)
      +finished : {G.waiting(G.run(fuel, g, st)) == Nil{} : List<&2, U32>} = (%eq : {G.waiting(G.run(fuel, g, _)) == Nil{} : List<&2, U32>}; done)
      +has = In.append.left(kids, todo, q, ask)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out), st, eq) : C.Marked(q, G.run(fuel, g, _))
      C.includes(fuel, ctx, q, st, code, Range.at(G.waiting(st), C.size(ctx), q, live, has), live, Inr{has}, finished)
    case Terminal{}:
      +g = C.graph(ctx)
      +st : G.Walk = G.Walk{List.append(&2, U32, G.succ(g, p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(g, p), p, out)}
      +eq = C.fresh.visit(ctx, p, todo, past, out)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out), st, eq) : Cover.In(p, G.raw(G.run(fuel, g, _)))
      keeps.out(fuel, ctx, p, st, emit.head(G.emits(g, p), p, out, ask))

def Unmarked(+q: U32, st: G.Walk) -> Data:
  {Budget.marked(C.seen(st), q) == False{} : Bool}

def no(+q: U32, +st: G.Walk, absent: Unmarked(q, st), present: C.Marked(q, st)) -> Empty:
  B.false_ne_true()(Equal.trans(Bool, False{}, Budget.marked(C.seen(st), q), True{},
    Equal.sym(Bool, Budget.marked(C.seen(st), q), False{}, absent), present))

def unset(hit: Bool, +ctx: C.Context, +p: U32, +q: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    code: C.Bounded<C.instructions(ctx)>, pf: Target.At(C.size(ctx), p), qf: Target.At(C.size(ctx), q),
    exact: {U32.is_eq(p, q) == False{} : Bool}, old: {Budget.marked(past, q) == False{} : Bool}) ->
    Unmarked(q, G.visit(hit, C.graph(ctx), p, todo, past, out)):
  match hit:
    case True{}:
      old
    case False{}:
      +g = C.graph(ctx)
      %Equal.sym(G.Walk, G.visit(False{}, g, p, todo, past, out),
        G.Walk{List.append(&2, U32, G.succ(g, p), todo), R.trie.set(Unit, past, p, Unit{}), G.emit(G.emits(g, p), p, out)},
        C.fresh.visit(ctx, p, todo, past, out)) : Unmarked(q, _)
      Equal.trans(Bool, Budget.marked(R.trie.set(Unit, past, p, Unit{}), q), Budget.marked(past, q), False{},
        C.mark(ctx, past, p, q, False{}, code, pf, qf, exact), old)

def selected(hit: Bool, +goal: Goal, +fuel: Nat, +ctx: C.Context, +p: U32, +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>,
    code: C.Bounded<C.instructions(ctx)>, valid: Range.Live(G.waiting(G.visit(hit, C.graph(ctx), p, todo, past, out)), C.size(ctx)),
    ask: Ask(goal, C.graph(ctx), p), prev: {Budget.marked(past, p) == False{} : Bool}, hit_eq: {Budget.marked(past, p) == hit : Bool},
    done: {G.waiting(G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out))) == Nil{} : List<&2, U32>}) ->
    Report(goal, p, G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out))):
  match hit:
    case True{}:
      Empty.absurd(Report(goal, p, G.run(fuel, C.graph(ctx), G.Walk{todo, past, out})), no(p, G.Walk{todo, past, out}, prev, hit_eq))
    case False{}:
      started(goal, fuel, ctx, p, todo, past, out, code, valid, ask, done)

def dispatch(same: Bool, +hit: Bool, +goal: Goal, +fuel: Nat, +ctx: C.Context, +p: U32, +q: U32,
    +todo: List<&2, U32>, +past: R.Trie<Unit>, +out: List<&2, U32>, code: C.Bounded<C.instructions(ctx)>,
    pcap: Target.At(C.size(ctx), p), qcap: Target.At(C.size(ctx), q),
    valid: Range.Live(G.waiting(G.visit(hit, C.graph(ctx), p, todo, past, out)), C.size(ctx)),
    eq: {U32.is_eq(p, q) == same : Bool}, ask: Ask(goal, C.graph(ctx), q), hit_eq: {Budget.marked(past, p) == hit : Bool},
    prev: {Budget.marked(past, q) == False{} : Bool},
    done: {G.waiting(G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out))) == Nil{} : List<&2, U32>},
    more: Unmarked(q, G.visit(hit, C.graph(ctx), p, todo, past, out)) -> Report(goal, q, G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out)))) ->
    Report(goal, q, G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out))):
  match same:
    case True{}:
      +equal = Word.eq.word(p, q, eq)
      %equal : Report(goal, _, G.run(fuel, C.graph(ctx), G.visit(hit, C.graph(ctx), p, todo, past, out)))
      selected(hit, goal, fuel, ctx, p, todo, past, out, code, valid, (%Equal.sym(U32, p, q, equal) : Ask(goal, C.graph(ctx), _); ask),
        (%Equal.sym(U32, p, q, equal) : {Budget.marked(past, _) == False{} : Bool}; prev), hit_eq, done)
    case False{}:
      more(unset(hit, ctx, p, q, todo, past, out, code, pcap, qcap, eq, prev))

def first(fuel: Nat, +goal: Goal, +ctx: C.Context, +q: U32, +st: G.Walk, +code: C.Bounded<C.instructions(ctx)>, +qcap: Target.At(C.size(ctx), q),
    live: Range.Live(G.waiting(st), C.size(ctx)), +ask: Ask(goal, C.graph(ctx), q), absence: Unmarked(q, st),
    +done: {G.waiting(G.run(fuel, C.graph(ctx), st)) == Nil{} : List<&2, U32>}, finally: C.Marked(q, G.run(fuel, C.graph(ctx), st))) ->
    Report(goal, q, G.run(fuel, C.graph(ctx), st)):
  match fuel st:
    case 0n +init:
      Empty.absurd(Report(goal, q, init), no(q, init, absence, finally))
    case 1n+ +unused G.Walk{Nil{}, +past, +out}:
      +init : G.Walk = G.Walk{Nil{}, past, out}
      Empty.absurd(Report(goal, q, init), no(q, init, absence, finally))
    case 1n+f G.Walk{Con{+p, +todo}, +past, +out}:
      (+head, rest) = live
      +hit = Budget.marked(past, p)
      +next = G.visit(hit, C.graph(ctx), p, todo, past, out)
      +valid = C.valid.bounded(hit, ctx, p, todo, past, out, code, head, rest)
      dispatch(U32.is_eq(p, q), hit, goal, f, ctx, p, q, todo, past, out, code, head, qcap, valid, {==}, ask, {==}, absence, done,
        proof => first(f, goal, ctx, q, next, code, qcap, valid, ask, proof, done, finally))
