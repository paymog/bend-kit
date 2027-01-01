import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-scan-proof.bend as S
import ./pike-skip-proof.bend as Plain
import ./dfa-first-proof.bend as First
import ./dfa-search-proof.bend as Search
import ./pike-source-proof.bend as Origin

# The canonical unskipped Pike result carries a path for the exact winning
# capture vector, even when the winning thread was saved on an earlier round.
def Live(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, vm: R.Vm) -> Data:
  R.Vm{xs, best} = vm
  +Sigma<P.Threads(world, prog, init, at, xs), _ => S.Best(world, prog, init, best)>

def seed.append(xs: List<&2, R.Th>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At,
    root: P.Root(world, at), valid: P.Threads(world, prog, init, at, xs)) -> P.Threads(world, prog, init, at, R.seed(None{}, xs, init)):
  match xs:
    case Nil{}:
      ((P.Seed{}, ({==}, ({==}, root))), Unit{})
    case Con{_, tail}:
      (head, rest) = valid
      (head, seed.append(tail, world, prog, init, at, root, rest))

def seed(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>,
    +at: P.At, root: P.Root(world, at), valid: P.Threads(world, prog, init, at, xs)) -> P.Threads(world, prog, init, at, R.seed(best, xs, init)):
  match best:
    case None{}:
      seed.append(xs, world, prog, init, at, root, valid)
    case Some{_}:
      valid

def close(st: R.Sc, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    root: P.Root(world, P.At{pos, prev, s}), valid: S.Closing(world, prog, init, P.At{pos, prev, s}, st)) ->
    Live(world, prog, init, P.At{pos, prev, s}, R.run.close(st, prog, fuel, init, None{}, pos, prev, String.get(s, 0n))):
  R.Sc{+items, +best, _} = st
  (paths, saved) = valid
  +at = {P.At{pos, prev, s} : P.At}
  +q = R.seed(best, List.reverse(&2, R.Th, items), init)
  %Equal.sym(Bool, R.seed.skip(items, best, None{}, String.get(s, 0n)), False{}, Search.seed.unfiltered(items, best, String.get(s, 0n))) :
    Live(world, prog, init, at, R.run.seed(_, items, best, prog, fuel, init, pos, prev, String.get(s, 0n)))
  (P.close(fuel, world, prog, init, pos, prev, s, R.Cl{q, R.TTip{}, Nil{}},
    (seed(best, List.reverse(&2, R.Th, items), world, prog, init, at, root, P.reverse(world, prog, init, at, items, Nil{}, paths, Unit{})), Unit{})), saved)

def scan(vm: R.Vm, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +any: Bool,
    valid: Live(world, prog, init, P.At{pos, prev, s}, vm)) -> S.Scanned(world, prog, init, P.At{pos, prev, s}, First.scan.vm(vm, prog, String.get(s, 0n), any)):
  R.Vm{threads, +best} = vm
  (paths, saved) = valid
  S.scan(threads, world, prog, init, pos, prev, s, any, R.Sc{Nil{}, best, False{}}, paths, (Unit{}, saved))

def saved(+world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, +st: R.Sc,
    scanned: S.Scanned(world, prog, init, at, st)) -> S.Best(world, prog, init, R.run.end(st)):
  R.Sc{_, _, _} = st
  (_, done) = scanned
  done

def eof(vm: R.Vm, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    valid: Live(world, prog, init, P.At{pos, prev, SNil{}}, vm)) ->
    S.Best(world, prog, init, R.run(1n, SNil{}, prog, fuel, init, None{}, None{}, None{}, any, pos, vm)):
  R.Vm{+xs, +best} = vm
  saved(world, prog, init, P.At{pos, prev, SNil{}}, R.scan(xs, prog, None{}, any, R.Sc{Nil{}, best, False{}}),
    scan(R.Vm{xs, best}, world, prog, init, pos, prev, SNil{}, any, valid))

def preserve(s: String, +world: Origin.Source, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    +vm: R.Vm, root: P.Root(world, P.At{pos, prev, s}), valid: Live(world, prog, init, P.At{pos, prev, s}, vm)) ->
    S.Best(world, prog, init, R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, pos, vm)):
  match s:
    case SNil{}:
      eof(vm, world, prog, init, fuel, pos, prev, any, valid)
    case SCon{Chr{+c}, +t}:
      +st = First.scan.vm(vm, prog, Some{Chr{c}}, any)
      +p = (pos + 1 : U32)
      +next = R.run.close(st, prog, fuel, init, None{}, p, Some{Chr{c}}, String.get(t, 0n))
      +placed = Origin.step(world, pos, c, prev, t, root)
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, R.run(2n+String.length(t), SCon{Chr{c}, t}, prog, fuel, init, None{}, None{}, None{}, any, pos, vm),
        R.run(1n+String.length(t), t, prog, fuel, init, None{}, None{}, None{}, any, p, next),
        Plain.plain.step(String.length(t), t, c, prog, fuel, init, any, pos, vm)) : S.Best(world, prog, init, _)
      preserve(t, world, prog, init, fuel, p, Some{Chr{c}}, any, next, placed,
        close(st, world, prog, init, fuel, p, Some{Chr{c}}, t, placed, scan(vm, world, prog, init, pos, prev, SCon{Chr{c}, t}, any, valid)))

def start(+s: String, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool) ->
    S.Best(Origin.Source{s, pos, prev}, prog, init, Plain.plain.seed(s, prog, fuel, init, any, pos, prev)):
  +vm = Plain.seeded(None{}, prog, fuel, pos, prev, String.get(s, 0n), init)
  +world : Origin.Source = Origin.Source{s, pos, prev}
  +root = Origin.start(s, pos, prev)
  preserve(s, world, prog, init, fuel, pos, prev, any, vm, root, close(R.Sc{Nil{}, None{}, False{}}, world, prog, init, fuel, pos, prev, s, root, (Unit{}, Unit{})))
