import Base
import ./regex.bend as R
import ./capture-buffer-proof.bend as Buffer
import ./capture-cold-buffer-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-reset-proof.bend as Reset
import ./capture-frontier-proof.bend as Frontier
import ./capture-same-proof.bend as Same
import ./closure-budget-proof.bend as Mark
import ./closure-graph-proof.bend as G
import ./closure-size-proof.bend as Size
import ./trie-lookup-proof.bend as Trie
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# The first-set walk tracks visited PCs in a list; Pike tracks them in a trie.
def Seen(xs: List<&2, U32>) -> R.Trie<Unit>:
  match xs:
    case Nil{}:
      R.TTip{}
    case Con{p, t}:
      R.trie.set(Unit, Seen(t), p, Unit{})

def Keys(xs: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{p, tail}:
      +Sigma<{U32.is_eq(p, 4294967295) == False{} : Bool}, _ => Keys(tail)>

def below(+p: U32, no: {U32.is_eq(p, 4294967295) == False{} : Bool}, top: {p == 4294967295 : U32}) -> Empty:
  +bad : {True{} == False{} : Bool} = (%top : {U32.is_eq(_, 4294967295) == False{} : Bool}; no)
  B.true_ne_false()(bad)

def or.any(a: Bool, +b: Bool) -> {Bool.or(a, b) == List.any.if(_ => b, a) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def marked(xs: List<&2, U32>, +pc: U32, +fit: {U32.is_eq(pc, 4294967295) == False{} : Bool}, keys: Keys(xs)) ->
    {Mark.marked(Seen(xs), pc) == List.contains(~U32, ~U32.is_eq, xs, pc) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+p, +t}:
      (key, rest) = keys
      +same = U32.is_eq(p, pc)
      +old = R.trie.at(Unit, Seen(t), pc)
      %Equal.sym(Maybe<&2, Unit>, R.trie.at(Unit, R.trie.set(Unit, Seen(t), p, Unit{}), pc), Bool.pick(Maybe<&2, Unit>, same, Some{Unit{}}, old),
        Trie.lookup.set(Unit, Seen(t), p, pc, Unit{}, below(p, key), below(pc, fit))) :
        {Maybe.is_some(&2, Unit, _) == List.contains(~U32, ~U32.is_eq, p <> t, pc) : Bool}
      %Equal.sym(Bool, Maybe.is_some(&2, Unit, Bool.pick(Maybe<&2, Unit>, same, Some{Unit{}}, old)), Bool.or(same, Mark.marked(Seen(t), pc)), Mark.mark.pick(same, old)) :
        {_ == List.contains(~U32, ~U32.is_eq, p <> t, pc) : Bool}
      %or.any(same, List.contains(~U32, ~U32.is_eq, t, pc)) : {Bool.or(same, Mark.marked(Seen(t), pc)) == _ : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(same, b), Mark.marked(Seen(t), pc), List.contains(~U32, ~U32.is_eq, t, pc), marked(t, pc, fit, rest))

def zero.key(-V: Data, prog: R.Trie<V>) -> {R.trie.get(V, prog, False{}, True{}, 0) == None{} : Maybe<&2, V>}:
  match prog:
    case R.TTip{}:
      {==}
    case R.TNode{_, lo, _}:
      zero.key(V, lo)

def no.top(xs: List<&2, U32>, ok: Keys(xs)) -> {List.contains(~U32, ~U32.is_eq, xs, 4294967295) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+p, +t}:
      (+fit, rest) = ok
      %Equal.sym(Bool, U32.is_eq(p, 4294967295), False{}, fit) :
        {List.any.if(_ => List.contains(~U32, ~U32.is_eq, t, 4294967295), _) == False{} : Bool}
      no.top(t, rest)

def length(sets: List<&2, R.Inst>) -> Nat:
  List.length(&2, R.Inst, sets)

def graph.prog(g: G.Graph) -> R.Trie<R.Inst>:
  G.Graph{prog, _, _} = g
  prog

def graph.prev(g: G.Graph) -> Maybe<&2, Char>:
  G.Graph{_, prev, _} = g
  prev

def graph.next(g: G.Graph) -> Maybe<&2, Char>:
  G.Graph{_, _, next} = g
  next

def Drained(first: Maybe<&2, List<&2, R.Inst>>, walk: G.Walk) -> Type:
  match first:
    case None{}:
      Unit
    case Some{sets}:
      {G.waiting(walk) == Nil{} : List<&2, U32>} & {Size.len(G.raw(walk)) == length(sets) : Nat}

def Next(+f: Nat, +g: G.Graph, state: R.Fs, +out: List<&2, U32>) -> Type:
  match state:
    case R.FsAny{}:
      Unit
    case R.Fs{todo, seen, sets}:
      Keys(seen) -> {Size.len(out) == length(sets) : Nat} ->
      Drained(R.first(f, False{}, graph.prog(g), R.Fs{todo, seen, sets}), G.run(f, g, G.Walk{todo, Seen(seen), out}))

def dead(f: Nat, +g: G.Graph, +start: G.Walk) -> Drained(R.first(f, False{}, graph.prog(g), R.FsAny{}), G.run(f, g, start)):
  match f:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

def expanded(inst: Maybe<&2, R.Inst>, +f: Nat, +g: G.Graph, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>,
    +sets: List<&2, R.Inst>, +out: List<&2, U32>, keys: Keys(pc <> seen), same: {Size.len(out) == length(sets) : Nat},
    inner: Next(f, g, R.first.inst(False{}, inst, pc, todo, pc <> seen, sets), G.raw(G.expand(inst, pc, graph.prev(g), graph.next(g), todo, Seen(pc <> seen), out)))) ->
    Drained(R.first(f, False{}, graph.prog(g), R.first.inst(False{}, inst, pc, todo, pc <> seen, sets)),
      G.run(f, g, G.expand(inst, pc, graph.prev(g), graph.next(g), todo, Seen(pc <> seen), out))):
  match inst:
    case None{}:
      dead(f, g, G.Walk{todo, Seen(pc <> seen), out})
    case Some{R.IAssert{+k}}:
      dead(f, g, G.expand(Some{R.IAssert{k}}, pc, graph.prev(g), graph.next(g), todo, Seen(pc <> seen), out))
    case Some{R.IMatch{}}:
      dead(f, g, G.Walk{todo, Seen(pc <> seen), pc <> out})
    case Some{R.IJmp{_}}:
      inner(keys, same)
    case Some{R.ISplit{_, _}}:
      inner(keys, same)
    case Some{R.ISave{_}}:
      inner(keys, same)
    case Some{R.ISet{_, _}}:
      inner(keys, Equal.cong(Nat, Nat, n => 1n+n, Size.len(out), length(sets), same))

def visited(hit: Bool, g: G.Graph, +f: Nat, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>,
    +sets: List<&2, R.Inst>, +out: List<&2, U32>, key: {U32.is_eq(pc, 4294967295) == False{} : Bool},
    keys: Keys(seen), same: {Size.len(out) == length(sets) : Nat},
    inner: Next(f, g, R.first.seen(False{}, hit, graph.prog(g), pc, todo, seen, sets), G.raw(G.visit(hit, g, pc, todo, Seen(seen), out)))) ->
    Drained(R.first(f, False{}, graph.prog(g), R.first.seen(False{}, hit, graph.prog(g), pc, todo, seen, sets)),
      G.run(f, g, G.visit(hit, g, pc, todo, Seen(seen), out))):
  match hit g:
    case True{} _:
      inner(keys, same)
    case False{} G.Graph{+p, +prev, +next}:
      expanded(R.trie.at(R.Inst, p, pc), f, G.Graph{p, prev, next}, pc, todo, seen, sets, out, (key, keys), same, inner)

def round(top: Bool, +g: G.Graph, +f: Nat, +pc: U32, +todo: List<&2, U32>, +seen: List<&2, U32>,
    +sets: List<&2, R.Inst>, +out: List<&2, U32>, +eq: {U32.is_eq(pc, 4294967295) == top : Bool},
    +keys: Keys(seen), same: {Size.len(out) == length(sets) : Nat},
    inner: Next(f, g, R.first.seen(False{}, List.contains(~U32, ~U32.is_eq, seen, pc), graph.prog(g), pc, todo, seen, sets),
      G.raw(G.visit(Mark.marked(Seen(seen), pc), g, pc, todo, Seen(seen), out)))) ->
    Drained(R.first(1n+f, False{}, graph.prog(g), R.Fs{pc <> todo, seen, sets}), G.run(1n+f, g, G.Walk{pc <> todo, Seen(seen), out})):
  match top:
    case False{}:
      +hit = List.contains(~U32, ~U32.is_eq, seen, pc)
      +test = Mark.marked(Seen(seen), pc)
      +proof = marked(seen, pc, eq, keys)
      %Equal.sym(Bool, test, hit, proof) :
        Drained(R.first(1n+f, False{}, graph.prog(g), R.Fs{pc <> todo, seen, sets}), G.run(f, g, G.visit(_, g, pc, todo, Seen(seen), out)))
      visited(hit, g, f, pc, todo, seen, sets, out, eq, keys, same,
        (%proof :
          Next(f, g, R.first.seen(False{}, hit, graph.prog(g), pc, todo, seen, sets), G.raw(G.visit(_, g, pc, todo, Seen(seen), out))); inner))
    case True{}:
      %Equal.sym(U32, pc, 4294967295, Word.eq.word(pc, 4294967295, eq)) :
        Drained(R.first(1n+f, False{}, graph.prog(g), R.Fs{_ <> todo, seen, sets}), G.run(1n+f, g, G.Walk{_ <> todo, Seen(seen), out}))
      %Equal.sym(Bool, List.contains(~U32, ~U32.is_eq, seen, 4294967295), False{}, no.top(seen, keys)) :
        Drained(R.first(f, False{}, graph.prog(g), R.first.seen(False{}, _, graph.prog(g), 4294967295, todo, seen, sets)),
          G.run(1n+f, g, G.Walk{4294967295 <> todo, Seen(seen), out}))
      %Equal.sym(Maybe<&2, R.Inst>, R.trie.at(R.Inst, graph.prog(g), 4294967295), None{}, zero.key(R.Inst, graph.prog(g))) :
        Drained(R.first(f, False{}, graph.prog(g), R.first.inst(False{}, _, 4294967295, todo, 4294967295 <> seen, sets)),
          G.run(1n+f, g, G.Walk{4294967295 <> todo, Seen(seen), out}))
      dead(f, g, G.visit(Mark.marked(Seen(seen), 4294967295), g, 4294967295, todo, Seen(seen), out))

def walk(f: Nat, +g: G.Graph, state: R.Fs, +out: List<&2, U32>) -> Next(f, g, state, out):
  match f state:
    case 0n _:
      match state:
        case R.FsAny{}:
          Unit{}
        case R.Fs{_, _, _}:
          _ => _ => Unit{}
    case 1n+_ R.FsAny{}:
      Unit{}
    case 1n+_ R.Fs{Nil{}, _, _}:
      _ => same => ({==}, same)
    case 1n+ +rest R.Fs{Con{+pc, +todo}, +seen, +sets}:
      +hit = List.contains(~U32, ~U32.is_eq, seen, pc)
      +state1 = R.first.seen(False{}, hit, graph.prog(g), pc, todo, seen, sets)
      +out1 = G.raw(G.visit(Mark.marked(Seen(seen), pc), g, pc, todo, Seen(seen), out))
      +keys => same => round(U32.is_eq(pc, 4294967295), g, rest, pc, todo, seen, sets, out, {==}, keys, same, walk(rest, g, state1, out1))

def SeedCount(result: Maybe<&2, List<&2, R.Inst>>, +frontier: List<&2, R.Th>) -> Data:
  match result:
    case None{}:
      Unit
    case Some{sets}:
      {Same.count(frontier) == length(sets) : Nat}

def graph.link(g: G.Graph, +f: Nat, +pos: U32, +st: R.Cl) ->
    {G.emitted(G.run(f, g, G.project(st))) == R.vm.pcs(R.close(f, graph.prog(g), pos, graph.prev(g), graph.next(g), st)) : List<&2, U32>}:
  G.Graph{p, prev, next} = g
  G.closes(f, p, pos, prev, next, st)

def frontier(result: Maybe<&2, List<&2, R.Inst>>, +g: G.Graph, +f: Nat, +pos: U32, +init: List<&2, Maybe<&2, U32>>,
    facts: Drained(result, G.run(f, g, G.Walk{[0], R.TTip{}, Nil{}}))) ->
    SeedCount(result, R.close(f, graph.prog(g), pos, graph.prev(g), graph.next(g), R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}})):
  match result:
    case None{}:
      Unit{}
    case Some{+sets}:
      (_, size) = facts
      +w = G.run(f, g, G.Walk{[0], R.TTip{}, Nil{}})
      +start = {R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}} : R.Cl}
      +closed = R.close(f, graph.prog(g), pos, graph.prev(g), graph.next(g), start)
      Equal.trans(Nat, Same.count(closed), Size.len(G.emitted(w)), length(sets),
        Equal.sym(Nat, Size.len(G.emitted(w)), Same.count(closed),
          Equal.trans(Nat, Size.len(G.emitted(w)), Size.len(R.vm.pcs(closed)), Same.count(closed),
            Equal.cong(List<&2, U32>, Nat, Size.len, G.emitted(w), R.vm.pcs(closed), graph.link(g, f, pos, start)),
            Size.pc.len(closed))),
        Equal.trans(Nat, Size.len(G.emitted(w)), Size.len(G.raw(w)), length(sets), Size.emitted.len(w), size))

# On success the first walk counts exactly the threads in a fresh Pike seed.
# The count is independent of captures and of the surrounding text.
def seed(+f: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +init: List<&2, Maybe<&2, U32>>) ->
    SeedCount(R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}), R.close(f, prog, pos, prev, next, R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}})):
  +g = {G.Graph{prog, prev, next} : G.Graph}
  +st = {R.Fs{[0], Nil{}, Nil{}} : R.Fs}
  frontier(R.first(f, False{}, prog, st), g, f, pos, init, walk(f, g, st, Nil{})(Unit{}, {==}))

def StartWidth(+sets: List<&2, R.Inst>, vm: R.Vm) -> Type:
  {Frontier.count(vm) == 0n : Nat} | {Frontier.count(vm) == length(sets) : Nat}

def seed.width(skip: Bool, +prog: R.Trie<R.Inst>, +f: Nat, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, R.run.seed(skip, Nil{}, None{}, prog, f, init, pos, prev, next)):
  match skip:
    case True{}:
      Inl{{==}}
    case False{}:
      +closed = R.close(f, prog, pos, prev, next, R.Cl{[R.Th{0, init}], R.TTip{}, Nil{}})
      count : SeedCount(Some{sets}, closed) =
        (%first : SeedCount(_, closed); seed(f, prog, pos, prev, next, init))
      Inr{count}

def packed.at(r: Array<U32> & Maybe<&2, Char>, +pos: U32, +d: R.Dc, +prog: R.Trie<R.Inst>, +f: Nat,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, Frontier.state(R.rb.seed.at(r, pos, d, prog, f, init, Some{sets}))):
  (_, prev) = r
  +next = R.Dc.char(d)
  seed.width(R.seed.skip(Nil{}, None{}, Some{sets}, next), prog, f, pos, prev, next, init, sets, first)

def packed(r: Array<U32> & R.Dc, +pos: U32, +prog: R.Trie<R.Inst>, +f: Nat,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, Frontier.state(R.rb.seed(r, pos, prog, f, init, Some{sets}))):
  (a, d) = r
  packed.at(R.prev.at(a, pos), pos, d, prog, f, init, sets, first)

def jump(r: Array<U32> & U32, +len: U32, +prog: R.Trie<R.Inst>, +f: Nat,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, Frontier.state(R.rb.skip(r, len, prog, f, init, Some{sets}))):
  (a, +k) = r
  packed(R.dec(a, len, k), k, prog, f, init, sets, first)

def idle.next(r: Array<U32> & R.Dc, +pos: U32, +c: U32, +prog: R.Trie<R.Inst>, +f: Nat,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, +any: Bool,
    first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, Frontier.state(R.rb.step(r, pos, R.Vm{Nil{}, None{}}, c, prog, f, init, Some{sets}, any))):
  (_, d) = r
  +next = R.Dc.char(d)
  seed.width(R.seed.skip(Nil{}, None{}, Some{sets}, next), prog, f, pos, Some{Chr{c}}, next, init, sets, first)

def idle(asc: Maybe<&2, R.Asc>, a: Array<U32>, +len: U32, +pos: U32, +c: U32, +prog: R.Trie<R.Inst>, +f: Nat,
    +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, +any: Bool,
    first: {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>}) ->
    StartWidth(sets, Frontier.state(R.rb.idle(asc, a, len, pos, c, prog, f, init, Some{sets}, any))):
  match asc:
    case None{}:
      idle.next(R.dec(a, len, pos), pos, c, prog, f, init, sets, any, first)
    case Some{m}:
      jump(R.skip.from(a, len, pos, m), len, prog, f, init, sets, first)

def Reserved(q: R.Qst, +sets: List<&2, R.Inst>) -> Type:
  match q:
    case R.QLive{ar}:
      N.le(length(sets), Cold.capacity(ar))
    case _:
      Unit

def active.width(+h: R.Th, +t: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +sets: List<&2, R.Inst>,
    width: StartWidth(sets, R.Vm{h <> t, best})) -> {Same.count(h <> t) == length(sets) : Nat}:
  match width:
    case Inl{empty}:
      Empty.absurd({Same.count(h <> t) == length(sets) : Nat}, B.false_ne_true()(
        Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), Same.count(h <> t), 0n, empty)))
    case Inr{sz}:
      sz

def active(+h: R.Th, +t: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +sets: List<&2, R.Inst>, -ar: R.Ar,
    +min: Nat, width: StartWidth(sets, R.Vm{h <> t, best}), loaded: Reset.Loaded(ar, h <> t, best, min)) ->
    Reserved(R.QLive{ar}, sets):
  (+d, (+a, (+b, (+n, (eq, (hd, (room, _))))))) = loaded
  %Equal.sym(R.Ar, ar, Buffer.loaded(a, b, n, U32.shln(1, d), R.Vm{h <> t, best}), eq) : Reserved(R.QLive{_}, sets)
  %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : N.le(length(sets), _)
  %active.width(h, t, best, sets, width) : N.le(_, L.pow2(d))
  room

def reserve(st: R.Vm, -ar: R.Ar, -q: R.Qst, +sets: List<&2, R.Inst>, +min: Nat,
    width: StartWidth(sets, st), loaded: Entry.loaded(st, ar, q, min)) -> Reserved(q, sets):
  match st:
    case R.Vm{Nil{}, None{}}:
      (exact, _) = loaded
      %Equal.sym(R.Qst, q, R.QIdle{ar}, exact) : Reserved(_, sets)
      Unit{}
    case R.Vm{Nil{}, Some{+b}}:
      (exact, _) = loaded
      %Equal.sym(R.Qst, q, R.QDone{b}, exact) : Reserved(_, sets)
      Unit{}
    case R.Vm{Con{+h, +t}, +b}:
      (exact, ready) = loaded
      %Equal.sym(R.Qst, q, R.QLive{ar}, exact) : Reserved(_, sets)
      active(h, t, b, sets, ar, min, width, ready)

def entry(r: R.Rq, +init: List<&2, Maybe<&2, U32>>, +sets: List<&2, R.Inst>, +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Frontier.count(Entry.machine(r)), lim), width: StartWidth(sets, Entry.machine(r))) ->
    Reserved(Entry.status(R.qa.seed(r, init)), sets):
  R.Rq{_, _, _, _, _, _, _, +st, _} = r
  -ar = R.ar.new(st, init)
  reserve(st, ar, R.qa.status(ar), sets, L.pow2(2n), width, Entry.new(st, init, lim, eq, fit))