import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as T

def filled(xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +i: U32) -> T.Tree<R.Th>:
  match xs:
    case Nil{}:
      a
    case Con{h, tail}:
      filled(tail, A.put(R.Th, a, i, h), (i + 1 : U32))

def fill(+xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +i: U32) ->
    {R.ar.fill(xs, T.reify(R.Th, a), i) == T.reify(R.Th, filled(xs, a, i)) : Array<R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      %A.put.bridge(R.Th, a, i, h) : {R.ar.fill(tail, _, (i + 1 : U32)) == T.reify(R.Th, filled(tail, A.put(R.Th, a, i, h), (i + 1 : U32))) : Array<R.Th>}
      fill(tail, A.put(R.Th, a, i, h), (i + 1 : U32))

def Source(seed: Bool, +i: U32, +old: T.Tree<R.Th>, +threads: List<&2, R.Th>) -> Data:
  match seed:
    case True{}:
      Unit
    case False{}:
      {List.get(&2, R.Th, threads, U32.to_nat(i)) == Some{T.read(R.Th, old, i)} : Maybe<&2, R.Th>}

def Sources(ops: List<&2, R.Op>, +old: T.Tree<R.Th>, +threads: List<&2, R.Th>) -> Data:
  match ops:
    case Nil{}:
      Unit
    case Con{R.Op{+i, _, _}, tail}:
      +Sigma<Source(U32.is_eq(i, R.seed.id()), i, old, threads), _ => Sources(tail, old, threads)>

def source.some(-a: Array<R.Th>, th: R.Th, +init: List<&2, Maybe<&2, U32>>) ->
    {R.ar.src.get((a, th)) == (a, R.caps.at(Some{th}, init)) : Array<R.Th> & List<&2, Maybe<&2, U32>>}:
  R.Th{_, _} = th
  {==}

def source(seed: Bool, +i: U32, +old: T.Tree<R.Th>, +threads: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    stored: Source(seed, i, old, threads)) ->
    {R.ar.src(seed, T.reify(R.Th, old), i, init) == (T.reify(R.Th, old), R.caps.of.if(seed, i, threads, init)) : Array<R.Th> & List<&2, Maybe<&2, U32>>}:
  match seed:
    case True{}:
      {==}
    case False{}:
      -a = T.reify(R.Th, old)
      +got = T.read(R.Th, old, i)
      %T.tree_get(R.Th, old, i) : {R.ar.src.get(_) == (a, R.caps.at(List.get(&2, R.Th, threads, U32.to_nat(i)), init)) : Array<R.Th> & List<&2, Maybe<&2, U32>>}
      %Equal.sym(Maybe<&2, R.Th>, List.get(&2, R.Th, threads, U32.to_nat(i)), Some{got}, stored) :
        {R.ar.src.get((a, got)) == (a, R.caps.at(_, init)) : Array<R.Th> & List<&2, Maybe<&2, U32>>}
      source.some(a, got, init)

def replay.th(+src: U32, +pc: U32, saves: List<&2, U32>, threads: List<&2, R.Th>, init: List<&2, Maybe<&2, U32>>, +pos: U32) -> R.Th:
  R.Th{pc, R.saves.put(saves, R.caps.of(src, threads, init), pos)}

def put(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +src: U32, +pc: U32, +saves: List<&2, U32>,
    +threads: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +i: U32,
    stored: Source(U32.is_eq(src, R.seed.id()), src, old, threads)) ->
    {R.ar.put(R.ar.src(U32.is_eq(src, R.seed.id()), T.reify(R.Th, old), src, init), T.reify(R.Th, spare), pc, saves, pos, i) ==
      (T.reify(R.Th, old), T.reify(R.Th, A.put(R.Th, spare, i, replay.th(src, pc, saves, threads, init, pos)))) : Array<R.Th> & Array<R.Th>}:
  -a = T.reify(R.Th, old)
  -b = T.reify(R.Th, spare)
  +th = replay.th(src, pc, saves, threads, init, pos)
  -set = T.reify(R.Th, A.put(R.Th, spare, i, th))
  -actual = R.ar.src(U32.is_eq(src, R.seed.id()), a, src, init)
  -model : Array<R.Th> & List<&2, Maybe<&2, U32>> = (a, R.caps.of(src, threads, init))
  %Equal.sym(Array<R.Th> & List<&2, Maybe<&2, U32>>, actual, model, source(U32.is_eq(src, R.seed.id()), src, old, threads, init, stored)) :
    {R.ar.put(_, b, pc, saves, pos, i) == (a, set) : Array<R.Th> & Array<R.Th>}
  Equal.cong(Array<R.Th>, Array<R.Th> & Array<R.Th>, out => (a, out), Array.set(R.Th, b, i, th), set,
    Equal.sym(Array<R.Th>, set, Array.set(R.Th, b, i, th), A.put.bridge(R.Th, spare, i, th)))

# Real indexed replay writes precisely the pure replay's threads into the
# spare buffer, preserving the old source buffer throughout the replay.
def replay(+ops: List<&2, R.Op>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +threads: List<&2, R.Th>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +i: U32, +cap: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    stored: Sources(ops, old, threads)) ->
    {R.ar.replay(ops, (T.reify(R.Th, old), T.reify(R.Th, spare)), init, pos, i, cap, best) ==
      R.Ar{T.reify(R.Th, filled(R.replay(ops, threads, init, pos), spare, i)), T.reify(R.Th, old),
        Packed.advance(List.length(&2, R.Op, ops), i), cap, best} : R.Ar}:
  match ops:
    case Nil{}:
      {==}
    case Con{R.Op{+src, +pc, +saves}, +tail}:
      (one, rest) = stored
      +dst = A.put(R.Th, spare, i, replay.th(src, pc, saves, threads, init, pos))
      +j = (i + 1 : U32)
      -a = T.reify(R.Th, old)
      -b = T.reify(R.Th, spare)
      -actual = R.ar.put(R.ar.src(U32.is_eq(src, R.seed.id()), a, src, init), b, pc, saves, pos, i)
      -model : Array<R.Th> & Array<R.Th> = (a, T.reify(R.Th, dst))
      %Equal.sym(Array<R.Th> & Array<R.Th>, actual, model, put(old, spare, src, pc, saves, threads, init, pos, i, one)) :
        {R.ar.replay(tail, _, init, pos, j, cap, best) ==
          R.Ar{T.reify(R.Th, filled(R.replay(tail, threads, init, pos), dst, j)), a, Packed.advance(List.length(&2, R.Op, tail), j), cap, best} : R.Ar}
      replay(tail, old, dst, threads, init, pos, j, cap, best, rest)

def read.back(fuel: Nat, +old: T.Tree<R.Th>, +i: U32, acc: List<&2, R.Th>) -> List<&2, R.Th>:
  match fuel:
    case 0n:
      acc
    case 1n+n:
      read.back(n, old, (i - 1 : U32), T.read(R.Th, old, i) <> acc)

def read.back.agrees(fuel: Nat, +old: T.Tree<R.Th>, +i: U32, +acc: List<&2, R.Th>) ->
    {R.ar.list.go(fuel, Array.get(R.Th, T.reify(R.Th, old), i), i, acc) ==
      (T.reify(R.Th, old), read.back(fuel, old, i, acc)) : Array<R.Th> & List<&2, R.Th>}:
  match fuel:
    case 0n:
      %T.tree_get(R.Th, old, i) : {R.ar.list.go(0n, _, i, acc) == (T.reify(R.Th, old), acc) : Array<R.Th> & List<&2, R.Th>}
      {==}
    case 1n+n:
      %T.tree_get(R.Th, old, i) :
        {R.ar.list.go(1n+n, _, i, acc) == (T.reify(R.Th, old), read.back(1n+n, old, i, acc)) : Array<R.Th> & List<&2, R.Th>}
      read.back.agrees(n, old, (i - 1 : U32), T.read(R.Th, old, i) <> acc)

def vm(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +cap: U32, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {R.ar.vm(R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best}) ==
      (R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best},
        R.Vm{read.back(U32.to_nat(count), old, (count - 1 : U32), Nil{}), best}) : R.Ar & R.Vm}:
  +i = (count - 1 : U32)
  -a = T.reify(R.Th, old)
  -b = T.reify(R.Th, spare)
  Equal.cong(Array<R.Th> & List<&2, R.Th>, R.Ar & R.Vm, r => R.ar.vm.put(r, b, count, cap, best),
    R.ar.list.go(U32.to_nat(count), Array.get(R.Th, a, i), i, Nil{}),
    (a, read.back(U32.to_nat(count), old, i, Nil{})), read.back.agrees(U32.to_nat(count), old, i, Nil{}))
