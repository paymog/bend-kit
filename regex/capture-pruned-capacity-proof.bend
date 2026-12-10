import Base
import ./regex.bend as R
import ./capture-close-proof.bend as Close
import ./capture-cold-buffer-proof.bend as Cold
import ./capture-first-proof.bend as First
import ./capture-fresh-proof.bend as Fresh
import ./capture-frontier-proof.bend as Frontier
import ./capture-learn-proof.bend as Learn
import ./capture-origin-proof.bend as Origin
import ./capture-same-proof.bend as Same
import ./capture-scan-proof.bend as Scan
import ./capture-seed-cover-proof.bend as Seed
import ./closure-cardinality-proof.bend as Size
import ./closure-graph-proof.bend as G
import ./closure-reach-proof.bend as In
import ./closure-size-proof.bend as Length
import ./closure-sound-proof.bend as Sound
import ./closure-unique-proof.bend as Unique
import ./dfa-first-proof.bend as Cover
import ./dfa-lead-closure-proof.bend as Row
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def SetInst(i: Maybe<&2, R.Inst>) -> Type:
  &neg:Bool -> &items:List<&2, R.Item> -> {i == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}

def set.at(i: Maybe<&2, R.Inst>, +pc: U32, +all: List<&2, U32>, row: Row.Row(i, pc, all, None{}), terminal: {G.terminal(i) == True{} : Bool}) -> SetInst(i):
  match i:
    case Some{R.ISet{neg, items}}:
      (neg, (items, {==}))
    case Some{R.IMatch{}}:
      match row:
    case Some{R.IJmp{+p}}:
      Empty.absurd(SetInst(Some{R.IJmp{p}}), B.false_ne_true()(terminal))
    case Some{R.ISplit{+a, +b}}:
      Empty.absurd(SetInst(Some{R.ISplit{a, b}}), B.false_ne_true()(terminal))
    case Some{R.ISave{+k}}:
      Empty.absurd(SetInst(Some{R.ISave{k}}), B.false_ne_true()(terminal))
    case Some{R.IAssert{+k}}:
      Empty.absurd(SetInst(Some{R.IAssert{k}}), B.false_ne_true()(terminal))
    case None{}:
      Empty.absurd(SetInst(None{}), B.false_ne_true()(terminal))

def term.tail(i: Maybe<&2, R.Inst>, +pc: U32, +q: U32, +t: List<&2, U32>, has: Row.In(q, t)) -> Row.In(q, Cover.terminal(i, pc, t)):
  match i:
    case Some{R.ISet{_, _}}:
      In.skip(pc, q, t, has)
    case Some{R.IJmp{_}}:
      has
    case Some{R.ISplit{_, _}}:
      has
    case Some{R.ISave{_}}:
      has
    case Some{R.IAssert{_}}:
      has
    case Some{R.IMatch{}}:
      has
    case None{}:
      has

def term.head(+p: U32, +q: U32, +t: List<&2, U32>, +prog: R.Trie<R.Inst>, +neg: Bool, +items: List<&2, R.Item>,
    same: {p == q : U32}, inst: {R.trie.at(R.Inst, prog, q) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}) ->
    Row.In(q, Cover.terminals(p <> t, prog)):
  %Equal.sym(U32, p, q, same) : Row.In(q, Cover.terminals(_ <> t, prog))
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, prog, q), Some{R.ISet{neg, items}}, inst) :
    Row.In(q, Cover.terminal(_, q, Cover.terminals(t, prog)))
  Cover.ref.head(q, Cover.terminals(t, prog))

def term.side(+p: U32, +q: U32, +t: List<&2, U32>, +prog: R.Trie<R.Inst>, +neg: Bool, +items: List<&2, R.Item>,
    +inst: {R.trie.at(R.Inst, prog, q) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, side: {p == q : U32} | Row.In(q, t),
    recur: Row.In(q, t) -> Row.In(q, Cover.terminals(t, prog))) -> Row.In(q, Cover.terminals(p <> t, prog)):
  match side:
    case Inl{same}:
      term.head(p, q, t, prog, neg, items, same, inst)
    case Inr{has}:
      term.tail(R.trie.at(R.Inst, prog, p), p, q, Cover.terminals(t, prog), recur(has))

def term.member(xs: List<&2, U32>, +q: U32, +prog: R.Trie<R.Inst>, +neg: Bool, +items: List<&2, R.Item>,
    +inst: {R.trie.at(R.Inst, prog, q) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}, member: Row.In(q, xs)) -> Row.In(q, Cover.terminals(xs, prog)):
  match xs:
    case Nil{}:
      member
    case Con{+p, +t}:
      term.side(p, q, t, prog, neg, items, inst, In.split(U32.is_eq(p, q), p, q, t, {==}, member), m => term.member(t, q, prog, neg, items, inst, m))

def collect(+all: List<&2, U32>, +q: U32, +prog: R.Trie<R.Inst>, member: Row.In(q, all),
    want: &neg:Bool -> &items:List<&2, R.Item> -> {R.trie.at(R.Inst, prog, q) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}) ->
    Row.In(q, Cover.terminals(all, prog)):
  (+neg, (+items, eq)) = want
  term.member(all, q, prog, neg, items, eq, member)

def refs(xs: List<&2, R.Th>, +all: List<&2, U32>, +prog: R.Trie<R.Inst>, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +rows: Row.Rows(all, all, prog, None{}), covered: Seed.Threads(xs, all), +fresh: {R.sym.fresh(R.sym.outs(xs)) == True{} : Bool},
    terms: Sound.Terminals(R.vm.pcs(xs), G.Graph{prog, prev, next})) -> Cover.Refs(R.vm.pcs(xs), Cover.terminals(all, prog)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Th{+pc, +caps}, +t}:
      (h, rest) = covered
      (isTerm, more) = terms
      +isSeed = Seed.from.seed(caps)
      +allSeed = R.sym.fresh(R.sym.outs(t))
      +member = Seed.fresh.head(isSeed, allSeed, pc, all, h, fresh)
      (collect(all, pc, prog, member, set.at(R.trie.at(R.Inst, prog, pc), pc, all, Row.row(all, all, prog, None{}, pc, member, rows), isTerm)),
        refs(t, all, prog, prev, next, rows, rest, Seed.fresh.tail(isSeed, allSeed, fresh), more))

def emitted(st: G.Walk, uniq: Unique.Distinct(G.raw(st))) -> Unique.Distinct(G.emitted(st)):
  G.Walk{_, _, out} = st
  Size.reversed(out, uniq)

def output(+f: Nat, +prog: R.Trie<R.Inst>, +c: U32, +seed: List<&2, R.Th>, +all: List<&2, U32>, +sets: List<&2, R.Inst>,
    +rows: Row.Rows(all, all, prog, None{}), width: Cover.Width(prog, all, sets),
    +covered: Seed.Threads(R.close(f, prog, 0, Some{Chr{c}}, Some{Chr{c}}, R.Cl{seed, R.TTip{}, Nil{}}), all),
    +fresh: {R.sym.fresh(R.sym.outs(R.close(f, prog, 0, Some{Chr{c}}, Some{Chr{c}}, R.Cl{seed, R.TTip{}, Nil{}}))) == True{} : Bool}) ->
    N.le(List.length(&2, R.Op, R.sym.outs(R.close(f, prog, 0, Some{Chr{c}}, Some{Chr{c}}, R.Cl{seed, R.TTip{}, Nil{}}))), First.length(sets)):
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  +g = {G.Graph{prog, ctx, ctx} : G.Graph}
  +pc = R.vm.pcs(seed)
  +start = {G.Walk{pc, R.TTip{}, Nil{}} : G.Walk}
  +w = G.run(f, g, start)
  +cl = {R.Cl{seed, R.TTip{}, Nil{}} : R.Cl}
  +out = R.close(f, prog, 0, ctx, ctx, cl)
  +same = G.closes(f, prog, 0, ctx, ctx, cl)
  uniq : Unique.Distinct(R.vm.pcs(out)) = (%same : Unique.Distinct(_); emitted(w, Unique.fresh(f, g, pc)))
  terms : Sound.Terminals(R.vm.pcs(out), g) = (%same : Sound.Terminals(_, g); Sound.terminal.emitted(w, g, Sound.terminal.walk(f, g, start, Unit{})))
  +n = Length.len(R.vm.pcs(out))
  +m = First.length(sets)
  %Equal.sym(Nat, List.length(&2, R.Op, R.sym.outs(out)), Same.count(out), Frontier.ops.count(out)) : N.le(_, m)
  %Length.pc.len(out) : N.le(_, m)
  %width : N.le(n, _)
  Size.bound(R.vm.pcs(out), Cover.terminals(all, prog), uniq, refs(out, all, prog, ctx, ctx, rows, covered, fresh, terms))

def closure(sc: R.Sc, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +prog: R.Trie<R.Inst>, +f: Nat, +c: U32,
    +last: U32, +sets: List<&2, R.Inst>, +pcs: List<&2, U32>, +ready: Scan.Valid(slots, U32.to_nat(last), sc),
    limit: {last == R.seed.id() : U32}, own: Seed.Unseeded(last, Fresh.items(sc)), code: Close.Code(slots, prog),
    +rows: Row.Rows(pcs, pcs, prog, None{}), root: Row.In(0, pcs), width: Cover.Width(prog, pcs, sets),
    fresh: {Fresh.flag(R.sym.close(sc, Learn.seen(prior), prog, f, slots, c)) == True{} : Bool}) ->
    N.le(List.length(&2, R.Op, Origin.ops(R.sym.close(sc, Learn.seen(prior), prog, f, slots, c))), First.length(sets)):
  R.Sc{+xs, +m, +stop} = sc
  (shape, _) = ready
  +symSeed = R.sym.caps(slots, R.seed.id())
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  +out = Learn.closed(f, prog, 0, c, m, xs, symSeed)
  +win = R.sym.hit(stop, m)
  +done = Learn.seen(prior) || stop
  +vm = R.run.close(R.Sc{xs, m, stop}, prog, f, symSeed, None{}, 0, ctx, ctx)
  +eq = Learn.close.off(f, prog, 0, c, m, xs, symSeed)
  only : {Fresh.flag(R.sym.lr(win, done, R.Vm{out, m})) == True{} : Bool} =
    (%eq : {Fresh.flag(R.sym.lr(win, done, _)) == True{} : Bool}; fresh)
  %Equal.sym(R.Vm, vm, R.Vm{out, m}, eq) : N.le(List.length(&2, R.Op, Origin.ops(R.sym.lr(win, done, _))), First.length(sets))
  output(f, prog, c, Learn.seeded(m, xs, symSeed), pcs, sets, rows, width,
    Seed.learned.out(slots, prog, f, c, None{}, pcs, xs, m, last, limit, own, shape, code, rows, root),
    Seed.fresh.tail(Bool.not(done), R.sym.fresh(R.sym.outs(out)), only))

def learned(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +prog: R.Trie<R.Inst>, +f: Nat, +c: U32,
    +any: Bool, +last: U32, +sets: List<&2, R.Inst>, limit: {last == R.seed.id() : U32}, +fit: N.le(Same.count(xs), U32.to_nat(last)),
    code: Close.Code(slots, prog), cover: Cover.Sized(Some{sets}, prog),
    fresh: {Fresh.flag(R.learn(R.Vm{xs, prior}, c, prog, f, slots, any)) == True{} : Bool}) ->
    N.le(List.length(&2, R.Op, Origin.ops(R.learn(R.Vm{xs, prior}, c, prog, f, slots, any))), First.length(sets)):
  (+pcs, (root, (rows, width))) = cover
  +base = {R.Sc{Nil{}, R.sym.best(prior), False{}} : R.Sc}
  +th = R.sym.ths(xs, slots, 0)
  +actual = R.scan(th, prog, Some{Chr{c}}, any, base)
  closure(actual, prior, slots, prog, f, c, last, sets, pcs, Scan.learned.valid(xs, slots, last, prog, c, any, prior, fit), limit,
    Seed.scan(th, slots, last, prog, c, any, base, Scan.live(xs, slots, 0, last, Same.span.zero(Same.count(xs), last, fit)), Unit{}),
    code, rows, root, width, fresh)

def both.fresh(fresh: Bool, +skip: Bool, both: {(fresh && skip) == True{} : Bool}) -> {fresh == True{} : Bool}:
  match fresh:
    case True{}:
      {==}
    case False{}:
      both

def guarded(skip: Bool, +ops: List<&2, R.Op>, +min: Nat, fit: {skip == True{} : Bool} -> N.le(List.length(&2, R.Op, ops), min)) ->
    Cold.Pruned(skip, ops, min):
  match skip:
    case True{}:
      fit({==})
    case False{}:
      Unit{}

# A pruned replay still has a cache entry. All its operations are seed-origin
# and lie in the distinct first-set frontier already reserved by the runner.
def ready(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +prog: R.Trie<R.Inst>, +f: Nat, +c: U32,
    +any: Bool, +last: U32, +sets: List<&2, R.Inst>, +next: Maybe<&2, Char>, +min: Nat, limit: {last == R.seed.id() : U32},
    fit: N.le(Same.count(xs), U32.to_nat(last)), code: Close.Code(slots, prog), room: N.le(First.length(sets), min),
    first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    Cold.Prior(Fresh.flag(R.learn(R.Vm{xs, prior}, c, prog, f, slots, any)), Some{sets}, next,
      Origin.ops(R.learn(R.Vm{xs, prior}, c, prog, f, slots, any)), min):
  +lr = R.learn(R.Vm{xs, prior}, c, prog, f, slots, any)
  +seeded = Fresh.flag(lr)
  +skip = R.seed.skip(Nil{}, None{}, Some{sets}, next)
  +ops = Origin.ops(lr)
  cover : Cover.Sized(Some{sets}, prog) = (%first : Cover.Sized(_, prog); Cover.sized(f, prog))
  guarded(seeded && skip, ops, min, pruned =>
    N.le_trans(List.length(&2, R.Op, ops), First.length(sets), min,
      learned(xs, prior, slots, prog, f, c, any, last, sets, limit, fit, code, cover, both.fresh(seeded, skip, pruned)), room))
