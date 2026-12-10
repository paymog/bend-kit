import Base
import ./regex.bend as R
import ./capture-cache-table-proof.bend as Cache
import ./capture-frontier-proof.bend as Frontier
import ./capture-learn-proof.bend as Learn
import ./capture-live-key-proof.bend as LiveKey
import ./capture-loop-induct-proof.bend as Induct
import ./dfa-learn-proof.bend as Row
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def moved(+rows: T.Tree<R.Sk>, +n: U32, +id: U32, +from: R.Sk, +to: R.Sk,
    eq: {from == to : R.Sk}, cell: Row.LiveCell(U32.is_ne(id, R.seed.id()), rows, U32.to_nat(n), from, id)) ->
    Row.LiveCell(U32.is_ne(id, R.seed.id()), rows, U32.to_nat(n), to, id):
  %eq : Row.LiveCell(U32.is_ne(id, R.seed.id()), rows, U32.to_nat(n), _, id)
  cell

def learned(+rows: T.Tree<R.Sk>, +n: U32, +row: U32, +dst: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +st: R.Vm, +c: U32,
    named: {R.vm.key(st) == T.read(R.Sk, rows, row) : R.Sk},
    keep: Cache.Target(rows, n, Cache.Machine{prog, fuel, slots, any}, T.read(R.Sk, rows, row), c, dst)) ->
    Row.LiveCell(U32.is_ne(dst, R.seed.id()), rows, U32.to_nat(n), Learn.key(R.learn(st, c, prog, fuel, slots, any)), dst):
  %Equal.sym(R.Lr, R.learn(st, c, prog, fuel, slots, any), Learn.from.key(R.vm.key(st), c, prog, fuel, slots, any),
      Learn.learn.key(st, c, prog, fuel, slots, any)) :
    Row.LiveCell(U32.is_ne(dst, R.seed.id()), rows, U32.to_nat(n), Learn.key(_), dst)
  %Equal.sym(R.Sk, R.vm.key(st), T.read(R.Sk, rows, row), named) :
    Row.LiveCell(U32.is_ne(dst, R.seed.id()), rows, U32.to_nat(n), Learn.key(Learn.from.key(_, c, prog, fuel, slots, any)), dst)
  keep

def replay(+rows: T.Tree<R.Sk>, +n: U32, +row: U32, +dst: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +st: R.Vm, +c: U32, +d: U32, +p: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, out: R.Vm,
    fit: N.le(Learn.vm.count(st), U32.to_nat(last)),
    +exact: {Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, p, start, Some{Chr{d}}) == out : R.Vm},
    named: {R.vm.key(st) == T.read(R.Sk, rows, row) : R.Sk},
    target: Cache.Target(rows, n, Cache.Machine{prog, fuel, slots, any}, T.read(R.Sk, rows, row), c, dst)) ->
    Induct.NamedAt(out, rows, n, dst):
  match out:
    case R.Vm{Nil{}, _}:
      Unit{}
    case R.Vm{Con{+h, +t}, +best}:
      +got = {R.Vm{h <> t, best} : R.Vm}
      +lr = R.learn(st, c, prog, fuel, slots, any)
      +rest = Learn.replay.lr(lr, st, init, p, start, Some{Chr{d}})
      nonempty : N.lt(0n, Frontier.count(rest)) = (%Equal.sym(R.Vm, rest, got, exact) : N.lt(0n, Frontier.count(_)); {==})
      +eq = Equal.trans(R.Sk, Learn.key(lr), R.vm.key(rest), R.vm.key(got),
        Equal.sym(R.Sk, R.vm.key(rest), Learn.key(lr), LiveKey.live(st, slots, last, prog, fuel, c, d, p, init, start, any, fit, nonempty)),
        Equal.cong(R.Vm, R.Sk, R.vm.key, rest, got, exact))
      moved(rows, n, dst, Learn.key(lr), R.vm.key(got), eq, learned(rows, n, row, dst, prog, fuel, slots, any, st, c, named, target))
