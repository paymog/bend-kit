import Base
import ./regex.bend as R
import ./bit-round-proof.bend as Bit
import ./bit-step-proof.bend as Rows
import ./bit-scan-proof.bend as Scan
import ./bit-projection-proof.bend as Project
import ./closure-coverage-proof.bend as C
import ./closure-graph-proof.bend as G
import ./closure-observe-proof.bend as Observe
import ./closure-sound-proof.bend as Sound
import ./closure-union-proof.bend as Union
import ./dfa-search-proof.bend as Search
import ./emit-target-proof.bend as Target
import bend-mathlib@0.8.0.0/nat.bend as N

# One epsilon route to a terminal is enough to set the corresponding bit.
def singleton(+ctx: C.Context, +seed: U32, +pc: U32, +q: Observe.Query, +code: C.Code(ctx),
    +seed_ok: Target.At(C.size(ctx), seed), fit: Observe.Fit(q), tags: Search.TagsWith(2n, Observe.prog(ctx)),
    path: Sound.Reach(C.graph(ctx), [seed], pc), terminal: {G.emits(C.graph(ctx), pc) == True{} : Bool},
    answer: {Observe.probe(q, Observe.prog(ctx), pc) == True{} : Bool}) -> {Observe.read(q, Observe.row(ctx, seed)) == True{} : Bool}:
  C.Context{+xs, +prev, +next} = ctx
  +here : C.Context = C.Context{xs, prev, next}
  +seeds = {[R.Th{seed, Nil{}}] : List<&2, R.Th>}
  +list = Observe.pcs(here, 0, seeds)
  found = Union.from.graph(here, 0, seeds, pc,
    Union.complete(here, [seed], pc, code, (seed_ok, Unit{}), Union.one.drains(here, seed, code, seed_ok), path, terminal))
  Equal.trans(Bool, Observe.read(q, Observe.row(here, seed)), Observe.observed(list, Observe.prog(here), q), True{},
    Observe.row.agrees(here, 0, seed, q, fit, tags), Observe.sound(list, Observe.prog(here), q, pc, found, answer))

def terminal(ctx: C.Context, +pc: U32) ->
    {G.emits(C.graph(ctx), pc) == G.terminal(R.trie.at(R.Inst, Observe.prog(ctx), pc)) : Bool}:
  C.Context{_, _, _} = ctx
  {==}

def emitted(+ctx: C.Context, +pc: U32, +inst: Maybe<&2, R.Inst>,
    eq: {R.trie.at(R.Inst, Observe.prog(ctx), pc) == inst : Maybe<&2, R.Inst>}, yes: {G.terminal(inst) == True{} : Bool}) ->
    {G.emits(C.graph(ctx), pc) == True{} : Bool}:
  %Equal.sym(Bool, G.emits(C.graph(ctx), pc), G.terminal(R.trie.at(R.Inst, Observe.prog(ctx), pc)), terminal(ctx, pc)) : {_ == True{} : Bool}
  %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, Observe.prog(ctx), pc), inst, eq) : {G.terminal(_) == True{} : Bool}
  yes

def set(+ctx: C.Context, +seed: U32, +pc: U32, +neg: Bool, +items: List<&2, R.Item>, +code: C.Code(ctx),
    start: Target.At(C.size(ctx), seed), fit: N.lt(U32.to_nat(pc), 32n), tags: Search.TagsWith(2n, Observe.prog(ctx)),
    path: Sound.Reach(C.graph(ctx), [seed], pc),
    +inst: {R.trie.at(R.Inst, Observe.prog(ctx), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>}) ->
    {Observe.read(Observe.Consume{U32.to_nat(pc)}, Observe.row(ctx, seed)) == True{} : Bool}:
  +q : Observe.Query = Observe.Consume{U32.to_nat(pc)}
  +pcop = R.trie.at(R.Inst, Observe.prog(ctx), pc)
  +dest : Maybe<&2, R.Inst> = Some{R.ISet{neg, items}}
  singleton(ctx, seed, pc, q, code, start, fit, tags, path,
    emitted(ctx, pc, dest, inst, {==}),
    (%Equal.sym(Maybe<&2, R.Inst>, pcop, dest, inst) : {Observe.probe.inst(q, _, pc) == True{} : Bool}; N.is_eq_refl(U32.to_nat(pc))))

def accept(+ctx: C.Context, +seed: U32, +pc: U32, +code: C.Code(ctx), start: Target.At(C.size(ctx), seed),
    tags: Search.TagsWith(2n, Observe.prog(ctx)), path: Sound.Reach(C.graph(ctx), [seed], pc),
    +inst: {R.trie.at(R.Inst, Observe.prog(ctx), pc) == Some{R.IMatch{}} : Maybe<&2, R.Inst>}) ->
    {Observe.read(Observe.Accept{}, Observe.row(ctx, seed)) == True{} : Bool}:
  +pcop = R.trie.at(R.Inst, Observe.prog(ctx), pc)
  +dest : Maybe<&2, R.Inst> = Some{R.IMatch{}}
  singleton(ctx, seed, pc, Observe.Accept{}, code, start, Unit{}, tags, path,
    emitted(ctx, pc, dest, inst, {==}),
    (%Equal.sym(Maybe<&2, R.Inst>, pcop, dest, inst) : {Observe.probe.inst(Observe.Accept{}, _, pc) == True{} : Bool}; {==}))

# No restart seed is added by the anchored reverse search.
def step(+xs: List<&2, R.Inst>, +view: Bit.View, +cur: U32, +c: U32, +pc: U32, +neg: Bool, +items: List<&2, R.Item>,
    +fit: N.le(List.length(&2, R.Inst, xs), 32n), small: N.lt(U32.to_nat(pc), 32n),
    inst: {R.trie.at(R.Inst, Observe.prog(Scan.next(xs, c, view)), pc) == Some{R.ISet{neg, items}} : Maybe<&2, R.Inst>},
    live: {Project.observed(U32.to_nat(pc), cur) == True{} : Bool}, text: {Bool.xor(neg, R.items.has(items, c)) == True{} : Bool},
    next: {Observe.read(Scan.query(view), Observe.row(Scan.next(xs, c, view), (pc + 1 : U32))) == True{} : Bool}) ->
    {Scan.outcome(xs, view, cur, c, R.Bs{0, False{}, False{}}) == True{} : Bool}:
  +ctx = Scan.next(xs, c, view)
  +prog = Observe.prog(ctx)
  +fuel = Union.Fuel(ctx)
  +r = Rows.row(fuel, prog, pc, neg, items)
  +rows = Rows.generated(xs, fuel, prog, 0)
  effect : {Bit.see(view, Bit.effect(r)) == True{} : Bool} = (
    %Equal.sym(Bool, Bit.see(view, Bit.effect(r)), Observe.read(Scan.query(view), Observe.row(ctx, (pc + 1 : U32))),
      Scan.effect.agrees(view, xs, c, pc, neg, items)) : {_ == True{} : Bool}
    next)
  Bit.source.observed(xs, prog, fuel, view, cur, c, R.Bs{0, False{}, False{}}, fit,
    Inr{Scan.bit.pack(rows, view, cur, c, r, Bit.actual.made(xs, fuel, pc, neg, items, fit, small, inst),
      Scan.both.true(Bit.active(r, cur, c), Bit.see(view, Bit.effect(r)),
        Scan.both.true(Project.observed(U32.to_nat(pc), cur), Bool.xor(neg, R.items.has(items, c)), live, text), effect))})
