import Base
import ./regex.bend as R
import ./closure-drain-proof.bend as Drain
import ./emit-target-proof.bend as Target
import ./emit-width-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

# At a fixed input position, captures do not affect epsilon edges.
def assertions(ok: Bool, +pc: U32) -> List<&2, U32>:
  match ok:
    case False{}:
      Nil{}
    case True{}:
      [(pc + 1 : U32)]

def edges(op: Maybe<&2, R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> List<&2, U32>:
  match op:
    case Some{R.IJmp{x}}:
      [x]
    case Some{R.ISplit{x, y}}:
      [x, y]
    case Some{R.ISave{_}}:
      [(pc + 1 : U32)]
    case Some{R.IAssert{k}}:
      assertions(R.assert.ok(k, prev, next), pc)
    case _:
      Nil{}

def terminal(op: Maybe<&2, R.Inst>) -> Bool:
  match op:
    case Some{R.IMatch{}}:
      True{}
    case Some{R.ISet{_, _}}:
      True{}
    case _:
      False{}

type Graph is Data:
  Graph{prog: R.Trie<R.Inst>, prev: Maybe<&2, Char>, next: Maybe<&2, Char>}

def succ(g: Graph, +pc: U32) -> List<&2, U32>:
  Graph{prog, prev, next} = g
  edges(R.trie.at(R.Inst, prog, pc), pc, prev, next)

def emits(g: Graph, pc: U32) -> Bool:
  Graph{prog, _, _} = g
  terminal(R.trie.at(R.Inst, prog, pc))

type Walk is Data:
  Walk{pending: List<&2, U32>, seen: R.Trie<Unit>, emitted: List<&2, U32>}

def project(st: R.Cl) -> Walk:
  R.Cl{todo, seen, out} = st
  Walk{R.vm.pcs(todo), seen, R.vm.pcs(out)}

def emit(ok: Bool, +pc: U32, out: List<&2, U32>) -> List<&2, U32>:
  match ok:
    case False{}:
      out
    case True{}:
      pc <> out

def expand(+op: Maybe<&2, R.Inst>, +pc: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, todo: List<&2, U32>,
    seen: R.Trie<Unit>, out: List<&2, U32>) -> Walk:
  Walk{List.append(&2, U32, edges(op, pc, prev, next), todo), seen, emit(terminal(op), pc, out)}

def visit(hit: Bool, +g: Graph, +pc: U32, todo: List<&2, U32>, seen: R.Trie<Unit>, out: List<&2, U32>) -> Walk:
  match hit:
    case True{}:
      Walk{todo, seen, out}
    case False{}:
      Graph{prog, prev, next} = g
      expand(R.trie.at(R.Inst, prog, pc), pc, prev, next, todo, R.trie.set(Unit, seen, pc, Unit{}), out)

def run(fuel: Nat, +g: Graph, st: Walk) -> Walk:
  match fuel:
    case 0n:
      st
    case 1n+f:
      match st:
        case Walk{Nil{}, seen, out}:
          Walk{Nil{}, seen, out}
        case Walk{Con{+pc, todo}, +seen, out}:
          run(f, g, visit(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc)), g, pc, todo, seen, out))

def assert.projects(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    {project(R.close.assert(ok, pc, caps, todo, seen, out)) ==
      Walk{List.append(&2, U32, assertions(ok, pc), R.vm.pcs(todo)), seen, R.vm.pcs(out)} : Walk}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def inst.projects(+op: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {project(R.close.inst(op, pc, caps, todo, seen, out, pos, prev, next)) == expand(op, pc, prev, next, R.vm.pcs(todo), seen, R.vm.pcs(out)) : Walk}:
  match op:
    case None{}:
      {==}
    case Some{R.IJmp{_}}:
      {==}
    case Some{R.ISplit{_, _}}:
      {==}
    case Some{R.ISave{_}}:
      {==}
    case Some{R.IAssert{k}}:
      assert.projects(R.assert.ok(k, prev, next), pc, caps, todo, seen, out)
    case Some{R.ISet{_, _}}:
      {==}
    case Some{R.IMatch{}}:
      {==}

def visit.projects(hit: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>,
    +seen: R.Trie<Unit>, +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    {project(R.close.seen(hit, prog, pc, caps, todo, seen, out, pos, prev, next)) ==
      visit(hit, Graph{prog, prev, next}, pc, R.vm.pcs(todo), seen, R.vm.pcs(out)) : Walk}:
  match hit:
    case True{}:
      {==}
    case False{}:
      inst.projects(R.trie.at(R.Inst, prog, pc), pc, caps, todo, R.trie.set(Unit, seen, pc, Unit{}), out, pos, prev, next)

def graph(fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    {project(Drain.finish(fuel, prog, pos, prev, next, st)) == run(fuel, Graph{prog, prev, next}, project(st)) : Walk}:
  match fuel st:
    case 0n _:
      {==}
    case 1n+_ R.Cl{Nil{}, _, _}:
      {==}
    case 1n+f R.Cl{Con{R.Th{+pc, +caps}, +todo}, +seen, +out}:
      +hit = Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc))
      +st2 = R.close.step(R.Th{pc, caps}, todo, seen, out, prog, pos, prev, next)
      %visit.projects(hit, prog, pc, caps, todo, seen, out, pos, prev, next) :
        {project(Drain.finish(f, prog, pos, prev, next, st2)) == run(f, Graph{prog, prev, next}, _) : Walk}
      graph(f, prog, pos, prev, next, st2)

def reverse.map(xs: List<&2, R.Th>, +acc: List<&2, R.Th>) ->
    {R.vm.pcs(List.reverse.go(&2, R.Th, xs, acc)) == List.reverse.go(&2, U32, R.vm.pcs(xs), R.vm.pcs(acc)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{pc, caps}, tail}:
      reverse.map(tail, R.Th{pc, caps} <> acc)

def raw(st: Walk) -> List<&2, U32>:
  Walk{_, _, out} = st
  out

def emitted(st: Walk) -> List<&2, U32>:
  List.reverse(&2, U32, raw(st))

def reverse.output(st: R.Cl) -> {emitted(project(st)) == R.vm.pcs(Drain.output(st)) : List<&2, U32>}:
  match st:
    case R.Cl{_, _, +out}:
      Equal.sym(List<&2, U32>, R.vm.pcs(List.reverse(&2, R.Th, out)), List.reverse(&2, U32, R.vm.pcs(out)), reverse.map(out, Nil{}))

def closes(+fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    {emitted(run(fuel, Graph{prog, prev, next}, project(st))) == R.vm.pcs(R.close(fuel, prog, pos, prev, next, st)) : List<&2, U32>}:
  %graph(fuel, prog, pos, prev, next, st) : {emitted(_) == R.vm.pcs(R.close(fuel, prog, pos, prev, next, st)) : List<&2, U32>}
  %Drain.finish.out(fuel, prog, pos, prev, next, st) :
    {emitted(project(Drain.finish(fuel, prog, pos, prev, next, st))) == R.vm.pcs(_) : List<&2, U32>}
  reverse.output(Drain.finish(fuel, prog, pos, prev, next, st))

def waiting(st: Walk) -> List<&2, U32>:
  Walk{todo, _, _} = st
  todo

def waiting.project(st: R.Cl) -> {waiting(project(st)) == R.vm.pcs(Drain.waiting(st)) : List<&2, U32>}:
  match st:
    case R.Cl{_, _, _}:
      {==}

def drains.bounded(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    +limit: Nat, fit: N.le(W.length(xs), limit), high: N.le(limit, U32.to_nat(4294967295)),
    edges_ok: Target.Program(xs, 0n, W.length(xs)), valid: Drain.Live(seeds, W.length(xs)),
    size: N.le(Drain.count(seeds), Nat.add(W.length(xs), 2n))) ->
    {waiting(run(Nat.add(Nat.mul(3n, W.length(xs)), 2n), Graph{R.trie.from(R.Inst, xs, 0, R.TTip{}), prev, next},
      Walk{R.vm.pcs(seeds), R.TTip{}, Nil{}})) == Nil{} : List<&2, U32>}:
  +n = W.length(xs)
  +fuel = Nat.add(Nat.mul(3n, n), 2n)
  +prog = R.trie.from(R.Inst, xs, 0, R.TTip{})
  +init : R.Cl = R.Cl{seeds, R.TTip{}, Nil{}}
  +last = Drain.finish(fuel, prog, pos, prev, next, init)
  %graph(fuel, prog, pos, prev, next, init) : {waiting(_) == Nil{} : List<&2, U32>}
  %Equal.sym(List<&2, U32>, waiting(project(last)), R.vm.pcs(Drain.waiting(last)), waiting.project(last)) : {_ == Nil{} : List<&2, U32>}
  Equal.cong(List<&2, R.Th>, List<&2, U32>, R.vm.pcs, Drain.waiting(last), Nil{},
    Drain.seeded.bounded(xs, pos, prev, next, seeds, limit, fit, high, edges_ok, valid, size))

def drains(+xs: List<&2, R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +seeds: List<&2, R.Th>,
    fit: N.le(W.length(xs), 32n), edges_ok: Target.Program(xs, 0n, W.length(xs)), valid: Drain.Live(seeds, W.length(xs)),
    size: N.le(Drain.count(seeds), Nat.add(W.length(xs), 2n))) ->
    {waiting(run(Nat.add(Nat.mul(3n, W.length(xs)), 2n), Graph{R.trie.from(R.Inst, xs, 0, R.TTip{}), prev, next},
      Walk{R.vm.pcs(seeds), R.TTip{}, Nil{}})) == Nil{} : List<&2, U32>}:
  drains.bounded(xs, pos, prev, next, seeds, 32n, fit, {==}, edges_ok, valid, size)
