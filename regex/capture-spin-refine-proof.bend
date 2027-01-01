import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-table-proof.bend as Cache
import ./capture-close-proof.bend as Close
import ./capture-same-proof.bend as Same
import ./capture-spin-proof.bend as Spin
import ./capture-spin-cursor-proof.bend as Walk
import ./dfa-column-proof.bend as Col
import ./dfa-search-proof.bend as Search
import ./pike-skip-proof.bend as Pike
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def engine(e: Cache.Machine, init: List<&2, Maybe<&2, U32>>) -> Pike.Engine:
  Cache.Machine{prog, fuel, _, any} = e
  Pike.Engine{prog, fuel, init, any}

def runner(e: Cache.Machine, init: List<&2, Maybe<&2, U32>>) -> Pike.Runner:
  Pike.Runner{engine(e, init), None{}, None{}, None{}}

def Code(e: Cache.Machine) -> Data:
  Cache.Machine{prog, _, slots, _} = e
  Close.Code(slots, prog)

def Tags(e: Cache.Machine) -> Data:
  Cache.Machine{prog, _, _, _} = e
  Search.ContextTags(False{}, prog)

def step(e: Cache.Machine, +st: R.Vm, +c: U32, +next: U32, +p: U32, +init: List<&2, Maybe<&2, U32>>) -> R.Vm:
  Cache.Machine{prog, fuel, _, any} = e
  R.run.step(st, prog, fuel, init, None{}, any, p, Chr{c}, Some{Chr{next}})

def known(+a: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +h: Cache.History, +dep: Nat, +cap: U32, +row: U32, +c: U32, +e: Cache.Machine,
    tdep: N.lt(Nat.add(dep, 7n), 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(dep)), sound: Cache.Sound(h, Cache.Snapshot{a, tab, n}, dep, e),
    mark: Spin.CellHit(tab, row, cap, c)) -> Cache.Hot(R.TrSame{}, a, n, e, row, c):
  (ascii, (id, same)) = mark
  +addr = Col.offset(row, c)
  %same : Cache.Entry(_, a, n, e, row, c)
  Cache.points(h, Cache.Snapshot{a, tab, n}, dep, e, tdep, sound)(row, c,
    N.lt_of_lt_of_le(U32.to_nat(row), U32.to_nat(cap), L.pow2(dep), Word.lt.nat(row, cap, id), cap.fit), Word.lt.nat(c, 128, ascii))

def cell(e: Cache.Machine, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +a: T.Tree<R.Sk>, +n: U32,
    +row: U32, +c: U32, +next: U32, +p: U32, +init: List<&2, Maybe<&2, U32>>, +last: U32, last.eq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, m}) == T.read(R.Sk, a, row) : R.Sk},
    code: Code(e), tags: Tags(e), mark: Cache.Hot(R.TrSame{}, a, n, e, row, c)) ->
    {step(e, R.Vm{xs, m}, c, next, p, init) == R.Vm{xs, m} : R.Vm}:
  Cache.Machine{+prog, +fuel, +slots, +any} = e
  (_, (dst, (exact, _))) = mark
  Cell.step.same(xs, m, T.read(R.Sk, a, row), row, dst, c, next, prog, fuel, slots, any, init, p, None{}, last, last.eq, fit, named, exact, code, tags)

def ref.step(e: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +c: U32, +d: U32, +s: String, +p: U32, st: R.Vm) ->
    {Pike.ref(SCon{Chr{c}, SCon{Chr{d}, s}}, runner(e, init), p, st) ==
      Pike.ref(SCon{Chr{d}, s}, runner(e, init), (p + 1 : U32), step(e, st, c, d, (p + 1 : U32), init)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Cache.Machine{+prog, +fuel, _, +any} = e
  R.Vm{+xs, +m} = st
  +vm = {R.Vm{xs, m} : R.Vm}
  +eng = {Pike.Engine{prog, fuel, init, any} : Pike.Engine}
  Pike.ref.next(SCon{Chr{d}, s}, c, eng, None{}, None{}, None{}, p, vm, R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, m, False{}}), {==})

def Answer() -> Data:
  Maybe<&2, List<&2, Maybe<&2, U32>>>

def prefix(n: Nat, s: String, +p: U32, +e: Cache.Machine, +xs: List<&2, R.Th>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +a: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +used: U32, +h: Cache.History, +dep: Nat, +cap: U32, +row: U32,
    +last: U32, +last.eq: {last == R.seed.id() : U32}, +fit: N.le(Same.count(xs), U32.to_nat(last)), +named: {R.vm.key(R.Vm{xs, m}) == T.read(R.Sk, a, row) : R.Sk},
    +code: Code(e), +tags: Tags(e), +tdep: N.lt(Nat.add(dep, 7n), 32n), +cap.fit: N.le(U32.to_nat(cap), L.pow2(dep)),
    +sound: Cache.Sound(h, Cache.Snapshot{a, tab, used}, dep, e), crossed: Walk.Crossed(n, s, tab, row, cap)) ->
    {Pike.ref(s, runner(e, init), p, R.Vm{xs, m}) ==
      Pike.ref(String.drop(s, n), runner(e, init), Packed.advance(n, p), R.Vm{xs, m}) : Answer()}:
  match n s:
    case 0n SNil{}:
      {==}
    case 0n SCon{_, _}:
      {==}
    case 1n+f SNil{}:
      Empty.absurd({Pike.ref(SNil{}, runner(e, init), p, R.Vm{xs, m}) ==
        Pike.ref(String.drop(SNil{}, 1n+f), runner(e, init), Packed.advance(1n+f, p), R.Vm{xs, m}) : Answer()}, crossed)
    case 1n+f SCon{Chr{+c}, SNil{}}:
      ((_, more), _) = crossed
      Empty.absurd({Pike.ref(SCon{Chr{c}, SNil{}}, runner(e, init), p, R.Vm{xs, m}) ==
        Pike.ref(String.drop(SCon{Chr{c}, SNil{}}, 1n+f), runner(e, init), Packed.advance(1n+f, p), R.Vm{xs, m}) : Answer()}, B.true_ne_false()(more))
    case 1n+ +f SCon{Chr{+c}, SCon{Chr{+next}, +s2}}:
      ((head, _), more) = crossed
      +s = {SCon{Chr{next}, s2} : String}
      +st = {R.Vm{xs, m} : R.Vm}
      +r = runner(e, init)
      +j = (p + 1 : U32)
      +l = Pike.ref(SCon{Chr{c}, s}, r, p, st)
      +b = Pike.ref(s, r, j, step(e, st, c, next, j, init))
      +z = Pike.ref(String.drop(s, f), r, Packed.advance(f, j), st)
      %Equal.sym(Answer(), l, b, ref.step(e, init, c, next, s2, p, st)) : {_ == z : Answer()}
      %Equal.sym(R.Vm, step(e, st, c, next, j, init), st,
        cell(e, xs, m, a, used, row, c, next, j, init, last, last.eq, fit, named, code, tags,
          known(a, tab, used, h, dep, cap, row, c, e, tdep, cap.fit, sound, head))) : {Pike.ref(s, r, j, _) == z : Answer()}
      prefix(f, s, j, e, xs, m, init, a, tab, used, h, dep, cap, row, last, last.eq, fit, named, code, tags, tdep, cap.fit, sound, more)
