import Base
import ./regex.bend as R
import ./closure-graph-proof.bend as G
import ./dfa-lead-closure-proof.bend as Cover
import ./dfa-first-proof.bend as Member
import ./closure-reach-proof.bend as In
import bend-mathlib@0.8.0.0/bool.bend as B

type Route is Data:
  Root{}
  Hop{from: U32, prior: Route}

def Path(route: Route, +g: G.Graph, +seeds: List<&2, U32>, +q: U32) -> Data:
  match route:
    case Root{}:
      Cover.In(q, seeds)
    case Hop{+p, prior}:
      +Sigma<Path(prior, g, seeds, p), _ => Cover.In(q, G.succ(g, p))>

def Reach(+g: G.Graph, +seeds: List<&2, U32>, +q: U32) -> Data:
  +Sigma<Route, route => Path(route, g, seeds, q)>

def follow(+g: G.Graph, +seeds: List<&2, U32>, +p: U32, +q: U32, found: Reach(g, seeds, p), edge: Cover.In(q, G.succ(g, p))) -> Reach(g, seeds, q):
  (route, proof) = found
  (Hop{p, route}, (proof, edge))

def Reached(xs: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{q, tail}:
      +Sigma<Reach(g, seeds, q), _ => Reached(tail, g, seeds)>

def roots(xs: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>, refs: Member.Refs(xs, seeds)) -> Reached(xs, g, seeds):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, t}:
      (point, rest) = refs
      ((Root{}, point), roots(t, g, seeds, rest))

def push(xs: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>, +p: U32, +found: Reach(g, seeds, p),
    refs: Member.Refs(xs, G.succ(g, p))) -> Reached(xs, g, seeds):
  match xs:
    case Nil{}:
      Unit{}
    case Con{q, t}:
      (edge, rest) = refs
      (follow(g, seeds, p, q, found, edge), push(t, g, seeds, p, found, rest))

def append(xs: List<&2, U32>, +ys: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>,
    x: Reached(xs, g, seeds), y: Reached(ys, g, seeds)) -> Reached(List.append(&2, U32, xs, ys), g, seeds):
  match xs:
    case Nil{}:
      y
    case Con{_, t}:
      (p, ps) = x
      (p, append(t, ys, g, seeds, ps, y))

def emits(flag: Bool, +g: G.Graph, +seeds: List<&2, U32>, +p: U32, +xs: List<&2, U32>,
    picked: Reach(g, seeds, p), rest: Reached(xs, g, seeds)) -> Reached(G.emit(flag, p, xs), g, seeds):
  match flag:
    case False{}:
      rest
    case True{}:
      (picked, rest)

def Sound(st: G.Walk, +g: G.Graph, +seeds: List<&2, U32>) -> Data:
  G.Walk{todo, _, out} = st
  +Sigma<Reached(todo, g, seeds), _ => Reached(out, g, seeds)>

def visit(hit: Bool, +g: G.Graph, +seeds: List<&2, U32>, +p: U32, +todo: List<&2, U32>, +seen: R.Trie<Unit>, +out: List<&2, U32>,
    +picked: Reach(g, seeds, p), tail: Reached(todo, g, seeds), old: Reached(out, g, seeds)) ->
    Sound(G.visit(hit, g, p, todo, seen, out), g, seeds):
  match hit g:
    case True{} G.Graph{_, _, _}:
      (tail, old)
    case False{} G.Graph{+prog, +prev, +next}:
      +here : G.Graph = G.Graph{prog, prev, next}
      +kids = G.succ(here, p)
      (append(kids, todo, here, seeds, push(kids, here, seeds, p, picked, Member.refs.self(kids)), tail),
        emits(G.emits(here, p), here, seeds, p, out, picked, old))

def walk(fuel: Nat, +g: G.Graph, +seeds: List<&2, U32>, +st: G.Walk, proof: Sound(st, g, seeds)) ->
    Sound(G.run(fuel, g, st), g, seeds):
  match fuel st:
    case 0n _:
      proof
    case 1n+_ G.Walk{Nil{}, _, _}:
      proof
    case 1n+f G.Walk{Con{+p, +todo}, +seen, +out}:
      ((root, rest), prev) = proof
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p))
      walk(f, g, seeds, G.visit(hit, g, p, todo, seen, out), visit(hit, g, seeds, p, todo, seen, out, root, rest, prev))

def reverse(xs: List<&2, U32>, +acc: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>,
    pending: Reached(xs, g, seeds), done: Reached(acc, g, seeds)) -> Reached(List.reverse.go(&2, U32, xs, acc), g, seeds):
  match xs:
    case Nil{}:
      done
    case Con{q, t}:
      (head, rest) = pending
      reverse(t, q <> acc, g, seeds, rest, (head, done))

def emitted(st: G.Walk, +g: G.Graph, +seeds: List<&2, U32>, proof: Sound(st, g, seeds)) -> Reached(G.emitted(st), g, seeds):
  match st:
    case G.Walk{_, _, out}:
      (_, done) = proof
      reverse(out, Nil{}, g, seeds, done, Unit{})

def emitted.seeded(+fuel: Nat, +g: G.Graph, +seeds: List<&2, U32>) ->
    Reached(G.emitted(G.run(fuel, g, G.Walk{seeds, R.TTip{}, Nil{}})), g, seeds):
  +init : G.Walk = G.Walk{seeds, R.TTip{}, Nil{}}
  emitted(G.run(fuel, g, init), g, seeds, walk(fuel, g, seeds, init, (roots(seeds, g, seeds, Member.refs.self(seeds)), Unit{})))

def point(+p: U32, +q: U32, +tail: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>, side: {p == q : U32} | Cover.In(q, tail),
    first: Reach(g, seeds, p), next: Cover.In(q, tail) -> Reach(g, seeds, q)) -> Reach(g, seeds, q):
  match side:
    case Inl{eq}:
      %eq : Reach(g, seeds, _)
      first
    case Inr{has}:
      next(has)

def at(xs: List<&2, U32>, +g: G.Graph, +seeds: List<&2, U32>, +q: U32, has: Cover.In(q, xs),
    all: Reached(xs, g, seeds)) -> Reach(g, seeds, q):
  match xs:
    case Nil{}:
      Empty.absurd(Reach(g, seeds, q), B.false_ne_true()(has))
    case Con{+p, +tail}:
      (first, rest) = all
      point(p, q, tail, g, seeds, In.split(U32.is_eq(p, q), p, q, tail, {==}, has), first, member => at(tail, g, seeds, q, member, rest))

def Source(+g: G.Graph, +seeds: List<&2, U32>, +q: U32) -> Data:
  +Sigma<U32, p => +Sigma<Cover.In(p, seeds), _ => Reach(g, [p], q)>>

def source.hop(+g: G.Graph, +seeds: List<&2, U32>, +p: U32, +q: U32, from: Source(g, seeds, p), edge: Cover.In(q, G.succ(g, p))) ->
    Source(g, seeds, q):
  (+start, (member, found)) = from
  (start, (member, follow(g, [start], p, q, found, edge)))

def source.path(route: Route, +g: G.Graph, +seeds: List<&2, U32>, +q: U32, proof: Path(route, g, seeds, q)) -> Source(g, seeds, q):
  match route:
    case Root{}:
      (q, (proof, (Root{}, Member.ref.head(q, Nil{}))))
    case Hop{+p, prev}:
      (root, edge) = proof
      source.hop(g, seeds, p, q, source.path(prev, g, seeds, p, root), edge)

def source(+g: G.Graph, +seeds: List<&2, U32>, +q: U32, found: Reach(g, seeds, q)) -> Source(g, seeds, q):
  (route, proof) = found
  source.path(route, g, seeds, q, proof)

def root.extend(+p: U32, +q: U32, +seeds: List<&2, U32>, side: {p == q : U32} | Cover.In(q, Nil{}), here: Cover.In(p, seeds)) ->
    Cover.In(q, seeds):
  match side:
    case Inl{eq}:
      %eq : Cover.In(_, seeds)
      here
    case Inr{none}:
      Empty.absurd(Cover.In(q, seeds), B.false_ne_true()(none))

def path.extend(+route: Route, +g: G.Graph, +seeds: List<&2, U32>, +p: U32, +q: U32, one: Path(route, g, [p], q), here: Cover.In(p, seeds)) ->
    Path(route, g, seeds, q):
  match route:
    case Root{}:
      root.extend(p, q, seeds, In.split(U32.is_eq(p, q), p, q, Nil{}, {==}, one), here)
    case Hop{from, prev}:
      (path, edge) = one
      (path.extend(prev, g, seeds, p, from, path, here), edge)

def extend(+g: G.Graph, +seeds: List<&2, U32>, +p: U32, +q: U32, one: Reach(g, [p], q), here: Cover.In(p, seeds)) -> Reach(g, seeds, q):
  (+route, path) = one
  (route, path.extend(route, g, seeds, p, q, path, here))

def Terminals(xs: List<&2, U32>, +g: G.Graph) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{pc, rest}:
      +Sigma<{G.emits(g, pc) == True{} : Bool}, _ => Terminals(rest, g)>

def add.terminal(flag: Bool, +g: G.Graph, +p: U32, +out: List<&2, U32>, rest: Terminals(out, g),
    eq: {G.emits(g, p) == flag : Bool}) -> Terminals(G.emit(flag, p, out), g):
  match flag:
    case False{}:
      rest
    case True{}:
      (eq, rest)

def out.visit(hit: Bool, +g: G.Graph, +p: U32, +todo: List<&2, U32>, +seen: R.Trie<Unit>, +out: List<&2, U32>,
    rest: Terminals(out, g)) -> Terminals(G.raw(G.visit(hit, g, p, todo, seen, out)), g):
  match hit g:
    case True{} G.Graph{_, _, _}:
      rest
    case False{} G.Graph{+prog, +prev, +next}:
      +here : G.Graph = G.Graph{prog, prev, next}
      add.terminal(G.emits(here, p), here, p, out, rest, {==})

def terminal.walk(fuel: Nat, +g: G.Graph, +st: G.Walk, proof: Terminals(G.raw(st), g)) -> Terminals(G.raw(G.run(fuel, g, st)), g):
  match fuel st:
    case 0n _:
      proof
    case 1n+_ G.Walk{Nil{}, _, _}:
      proof
    case 1n+f G.Walk{Con{+p, +todo}, +seen, +out}:
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, p))
      terminal.walk(f, g, G.visit(hit, g, p, todo, seen, out), out.visit(hit, g, p, todo, seen, out, proof))

def reverse.terminal(xs: List<&2, U32>, +acc: List<&2, U32>, +g: G.Graph, pending: Terminals(xs, g), done: Terminals(acc, g)) ->
    Terminals(List.reverse.go(&2, U32, xs, acc), g):
  match xs:
    case Nil{}:
      done
    case Con{p, tail}:
      (eq, rest) = pending
      reverse.terminal(tail, p <> acc, g, rest, (eq, done))

def terminal.emitted(st: G.Walk, +g: G.Graph, proof: Terminals(G.raw(st), g)) -> Terminals(G.emitted(st), g):
  match st:
    case G.Walk{_, _, out}:
      reverse.terminal(out, Nil{}, g, proof, Unit{})

def terminal.point(+p: U32, +q: U32, +tail: List<&2, U32>, +g: G.Graph, side: {p == q : U32} | Cover.In(q, tail),
    first: {G.emits(g, p) == True{} : Bool}, next: Cover.In(q, tail) -> {G.emits(g, q) == True{} : Bool}) -> {G.emits(g, q) == True{} : Bool}:
  match side:
    case Inl{eq}:
      %eq : {G.emits(g, _) == True{} : Bool}
      first
    case Inr{has}:
      next(has)

def terminal.at(xs: List<&2, U32>, +g: G.Graph, +q: U32, has: Cover.In(q, xs),
    all: Terminals(xs, g)) -> {G.emits(g, q) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({G.emits(g, q) == True{} : Bool}, B.false_ne_true()(has))
    case Con{+p, +tail}:
      (first, rest) = all
      terminal.point(p, q, tail, g, In.split(U32.is_eq(p, q), p, q, tail, {==}, has), first, member => terminal.at(tail, g, q, member, rest))

def emitted.terminal(+fuel: Nat, +g: G.Graph, +seeds: List<&2, U32>, +q: U32, has: Cover.In(q, G.emitted(G.run(fuel, g, G.Walk{seeds, R.TTip{}, Nil{}})))) ->
    {G.emits(g, q) == True{} : Bool}:
  +init : G.Walk = G.Walk{seeds, R.TTip{}, Nil{}}
  +result = G.run(fuel, g, init)
  terminal.at(G.emitted(result), g, q, has, terminal.emitted(result, g, terminal.walk(fuel, g, init, Unit{})))
