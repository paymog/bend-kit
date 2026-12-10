import Base
import ./regex.bend as R
import ./pike-path-proof.bend as P
import ./pike-path-scan-proof.bend as S
import ./pike-skip-proof.bend as Plain
import ./dfa-first-proof.bend as First
import ./dfa-search-proof.bend as Search

# The canonical unskipped Pike result carries a path for the exact winning
# capture vector, even when the winning thread was saved on an earlier round.
def Live(+prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, vm: R.Vm) -> Data:
  R.Vm{xs, best} = vm
  +Sigma<P.Threads(prog, init, at, xs), _ => S.Best(prog, init, best)>

def seed.append(xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At,
    valid: P.Threads(prog, init, at, xs)) -> P.Threads(prog, init, at, R.seed(None{}, xs, init)):
  match xs:
    case Nil{}:
      ((P.Seed{}, ({==}, {==})), Unit{})
    case Con{_, tail}:
      (head, rest) = valid
      (head, seed.append(tail, prog, init, at, rest))

def seed(best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>,
    +at: P.At, valid: P.Threads(prog, init, at, xs)) -> P.Threads(prog, init, at, R.seed(best, xs, init)):
  match best:
    case None{}:
      seed.append(xs, prog, init, at, valid)
    case Some{_}:
      valid

def close(st: R.Sc, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +s: String,
    valid: S.Closing(prog, init, P.At{pos, prev, s}, st)) ->
    Live(prog, init, P.At{pos, prev, s}, R.run.close(st, prog, fuel, init, None{}, pos, prev, String.get(s, 0n))):
  R.Sc{+items, +best, _} = st
  (paths, saved) = valid
  +at = {P.At{pos, prev, s} : P.At}
  +q = R.seed(best, List.reverse(&2, R.Th, items), init)
  %Equal.sym(Bool, R.seed.skip(items, best, None{}, String.get(s, 0n)), False{}, Search.seed.unfiltered(items, best, String.get(s, 0n))) :
    Live(prog, init, at, R.run.seed(_, items, best, prog, fuel, init, pos, prev, String.get(s, 0n)))
  (P.close(fuel, prog, init, pos, prev, s, R.Cl{q, R.TTip{}, Nil{}},
    (seed(best, List.reverse(&2, R.Th, items), prog, init, at, P.reverse(prog, init, at, items, Nil{}, paths, Unit{})), Unit{})), saved)

def scan(vm: R.Vm, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +s: String, +any: Bool,
    valid: Live(prog, init, P.At{pos, prev, s}, vm)) -> S.Scanned(prog, init, P.At{pos, prev, s}, First.scan.vm(vm, prog, String.get(s, 0n), any)):
  R.Vm{threads, +best} = vm
  (paths, saved) = valid
  S.scan(threads, prog, init, pos, prev, s, any, R.Sc{Nil{}, best, False{}}, paths, (Unit{}, saved))

def saved(+prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +at: P.At, +st: R.Sc,
    scanned: S.Scanned(prog, init, at, st)) -> S.Best(prog, init, R.run.end(st)):
  R.Sc{_, _, _} = st
  (_, done) = scanned
  done

def eof(vm: R.Vm, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    valid: Live(prog, init, P.At{pos, prev, SNil{}}, vm)) ->
    S.Best(prog, init, R.run(1n, SNil{}, prog, fuel, init, None{}, None{}, None{}, any, pos, vm)):
  R.Vm{+xs, +best} = vm
  saved(prog, init, P.At{pos, prev, SNil{}}, R.scan(xs, prog, None{}, any, R.Sc{Nil{}, best, False{}}),
    scan(R.Vm{xs, best}, prog, init, pos, prev, SNil{}, any, valid))

def preserve(s: String, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool,
    +vm: R.Vm, valid: Live(prog, init, P.At{pos, prev, s}, vm)) ->
    S.Best(prog, init, R.run(1n+String.length(s), s, prog, fuel, init, None{}, None{}, None{}, any, pos, vm)):
  match s:
    case SNil{}:
      eof(vm, prog, init, fuel, pos, prev, any, valid)
    case SCon{Chr{+c}, +t}:
      +st = First.scan.vm(vm, prog, Some{Chr{c}}, any)
      +p = (pos + 1 : U32)
      +next = R.run.close(st, prog, fuel, init, None{}, p, Some{Chr{c}}, String.get(t, 0n))
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, R.run(2n+String.length(t), SCon{Chr{c}, t}, prog, fuel, init, None{}, None{}, None{}, any, pos, vm),
        R.run(1n+String.length(t), t, prog, fuel, init, None{}, None{}, None{}, any, p, next),
        Plain.plain.step(String.length(t), t, c, prog, fuel, init, any, pos, vm)) : S.Best(prog, init, _)
      preserve(t, prog, init, fuel, p, Some{Chr{c}}, any, next,
        close(st, prog, init, fuel, p, Some{Chr{c}}, t, scan(vm, prog, init, pos, prev, SCon{Chr{c}, t}, any, valid)))

def start(+s: String, +prog: R.Trie<R.Inst>, +init: List<&2, Maybe<&2, U32>>, +fuel: Nat, +pos: U32, +prev: Maybe<&2, Char>, +any: Bool) ->
    S.Best(prog, init, Plain.plain.seed(s, prog, fuel, init, any, pos, prev)):
  +vm = Plain.seeded(None{}, prog, fuel, pos, prev, String.get(s, 0n), init)
  preserve(s, prog, init, fuel, pos, prev, any, vm, close(R.Sc{Nil{}, None{}, False{}}, prog, init, fuel, pos, prev, s, (Unit{}, Unit{})))
