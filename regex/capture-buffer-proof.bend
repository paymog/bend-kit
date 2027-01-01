import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-fill-proof.bend as Fill
import ./capture-origin-proof.bend as Origin
import ./capture-same-proof.bend as Same
import ./capture-scan-proof.bend as Scan
import ./capture-learn-proof.bend as Learn
import ./capture-close-proof.bend as C
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Each in-range position in a logical thread list corresponds to an
# initialized physical slot in the active capture buffer.
def Stored(+old: T.Tree<R.Th>, +xs: List<&2, R.Th>) -> Type:
  @+i:U32 -> N.lt(U32.to_nat(i), Same.count(xs)) ->
    {List.get(&2, R.Th, xs, U32.to_nat(i)) == Some{T.read(R.Th, old, i)} : Maybe<&2, R.Th>}

def get(xs: List<&2, R.Th>, k: Nat, fit: N.lt(k, Same.count(xs))) -> &v:R.Th -> {List.get(&2, R.Th, xs, k) == Some{v} : Maybe<&2, R.Th>}:
  match xs k:
    case Nil{} +i:
      Empty.absurd(&v:R.Th -> {None{} == Some{v} : Maybe<&2, R.Th>}, N.lt_zero(i)(fit))
    case Con{h, _} 0n:
      (h, {==})
    case Con{_, t} 1n+i:
      get(t, i, N.lt_of_succ_lt_succ(i, Same.count(t), fit))

def filled.idx(+i: U32) -> {Packed.advance(U32.to_nat(i), 0) == i : U32}:
  Packed.advance_value(i, L.pow2(32n), L.u32_to_nat_lt(i), N.le_refl(L.pow2(32n)))

def read.move(+old: T.Tree<R.Th>, +i: U32, +j: U32, +v: R.Th, +m: Maybe<&2, R.Th>,
    index: {i == j : U32}, one: {T.read(R.Th, old, i) == v : R.Th}, got: {m == Some{v} : Maybe<&2, R.Th>}) ->
    {m == Some{T.read(R.Th, old, j)} : Maybe<&2, R.Th>}:
  %index : {m == Some{T.read(R.Th, old, _)} : Maybe<&2, R.Th>}
  %Equal.sym(R.Th, T.read(R.Th, old, i), v, one) : {m == Some{_} : Maybe<&2, R.Th>}
  got

def filled.get(+xs: List<&2, R.Th>, +old: T.Tree<R.Th>, +d: Nat, hd: N.lt(d, 32n), +into: N.lt(L.pow2(d), L.pow2(32n)),
    shape: A.Shape(R.Th, d, old), +room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)), +i: U32, +fit: N.lt(U32.to_nat(i), Same.count(xs)),
    +v: R.Th, +e: {List.get(&2, R.Th, xs, U32.to_nat(i)) == Some{v} : Maybe<&2, R.Th>}) ->
    {List.get(&2, R.Th, xs, U32.to_nat(i)) == Some{T.read(R.Th, Ar.filled(xs, old, 0), i)} : Maybe<&2, R.Th>}:
  +n = U32.to_nat(i)
  read.move(Ar.filled(xs, old, 0), Packed.advance(n, 0), i, v, List.get(&2, R.Th, xs, n), filled.idx(i),
    Fill.filled.at(xs, n, v, old, 0, d, hd, into, shape, room, e, fit), e)

def filled.witness(+xs: List<&2, R.Th>, +old: T.Tree<R.Th>, +d: Nat, hd: N.lt(d, 32n), into: N.lt(L.pow2(d), L.pow2(32n)),
    shape: A.Shape(R.Th, d, old), room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)), +i: U32, fit: N.lt(U32.to_nat(i), Same.count(xs)),
    witness: &v:R.Th -> {List.get(&2, R.Th, xs, U32.to_nat(i)) == Some{v} : Maybe<&2, R.Th>}) ->
    {List.get(&2, R.Th, xs, U32.to_nat(i)) == Some{T.read(R.Th, Ar.filled(xs, old, 0), i)} : Maybe<&2, R.Th>}:
  (v, e) = witness
  filled.get(xs, old, d, hd, into, shape, room, i, fit, v, e)

def filled(+xs: List<&2, R.Th>, +old: T.Tree<R.Th>, +d: Nat, +hd: N.lt(d, 32n), +into: N.lt(L.pow2(d), L.pow2(32n)),
    +shape: A.Shape(R.Th, d, old), +room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d))) -> Stored(Ar.filled(xs, old, 0), xs):
  +i => +fit => filled.witness(xs, old, d, hd, into, shape, room, i, fit, get(xs, U32.to_nat(i), fit))

def source(seed: Bool, +i: U32, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>, origin: Origin.Source(seed, Same.count(xs), i),
    stored: Stored(old, xs)) -> Ar.Source(seed, i, old, xs):
  match seed:
    case True{}:
      Unit{}
    case False{}:
      stored(i, origin)

def sources(ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +old: T.Tree<R.Th>, +d: Nat, +hd: N.lt(d, 32n),
    +into: N.lt(L.pow2(d), L.pow2(32n)), +shape: A.Shape(R.Th, d, old), +room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)),
    live: Origin.Sources(ops, Same.count(xs))) -> Ar.Sources(ops, Ar.filled(xs, old, 0), xs):
  match ops:
    case Nil{}:
      Unit{}
    case Con{R.Op{+src, _, _}, tail}:
      (head, rest) = live
      +buf = Ar.filled(xs, old, 0)
      (source(U32.is_eq(src, R.seed.id()), src, buf, xs, head, filled(xs, old, d, hd, into, shape, room)),
        sources(tail, xs, old, d, hd, into, shape, room, rest))

def vm.result(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +cap: U32,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +xs: List<&2, R.Th>,
    back: {Ar.read.back(U32.to_nat(count), old, (count - 1 : U32), Nil{}) == xs : List<&2, R.Th>}) ->
    {R.ar.vm(R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best}) ==
      (R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best}, R.Vm{xs, best}) : R.Ar & R.Vm}:
  %back : {R.ar.vm(R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best}) ==
    (R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, best}, R.Vm{_, best}) : R.Ar & R.Vm}
  Ar.vm(old, spare, count, cap, best)

def vm(+xs: List<&2, R.Th>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +cap: U32, +prev: U32, +d: Nat,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, hd: N.lt(d, 32n), into: N.lt(L.pow2(d), L.pow2(32n)),
    shape: A.Shape(R.Th, d, old), room: N.le(Same.count(xs), L.pow2(d)), size: {U32.to_nat(count) == Same.count(xs) : Nat},
    zero: {(prev + 1 : U32) == 0 : U32}) ->
    {R.ar.vm(R.Ar{T.reify(R.Th, Ar.filled(xs, old, 0)), T.reify(R.Th, spare), count, cap, best}) ==
      (R.Ar{T.reify(R.Th, Ar.filled(xs, old, 0)), T.reify(R.Th, spare), count, cap, best}, R.Vm{xs, best}) : R.Ar & R.Vm}:
  vm.result(Ar.filled(xs, old, 0), spare, count, cap, best, xs, Fill.back.zero(xs, old, count, prev, d, hd, into, shape, room, size, zero))

def Winner(no_hit: Bool, +hit: U32, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>) -> Data:
  match no_hit:
    case True{}:
      Unit
    case False{}:
      +i = (hit - 1 : U32)
      Ar.Source(U32.is_eq(i, R.seed.id()), i, old, xs)

def best(no_hit: Bool, +hit: U32, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, stored: Winner(no_hit, hit, old, xs)) ->
    {R.ar.best.none(no_hit, T.reify(R.Th, old), hit, init, prior) ==
      (T.reify(R.Th, old), R.replay.best(no_hit, hit, xs, init, prior)) : Array<R.Th> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match no_hit:
    case True{}:
      {==}
    case False{}:
      +i = (hit - 1 : U32)
      +seed = U32.is_eq(i, R.seed.id())
      %Equal.sym(Array<R.Th> & List<&2, Maybe<&2, U32>>, R.ar.src(seed, T.reify(R.Th, old), i, init),
          (T.reify(R.Th, old), R.caps.of(i, xs, init)), Ar.source(seed, i, old, xs, init, stored)) :
        {R.ar.best.get(_) == (T.reify(R.Th, old), Some{R.caps.of(i, xs, init)}) : Array<R.Th> & Maybe<&2, List<&2, Maybe<&2, U32>>>}
      {==}

def loaded(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +cap: U32, state: R.Vm) -> R.Ar:
  R.Vm{ths, best} = state
  R.Ar{T.reify(R.Th, Ar.filled(ths, old, 0)), T.reify(R.Th, spare), count, cap, best}

def fresh.result(skip: Bool, +ops: List<&2, R.Op>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>,
    +cap: U32, +init: List<&2, Maybe<&2, U32>>, +pos: U32) -> R.Ar:
  match skip:
    case True{}:
      loaded(old, spare, 0, cap, R.Vm{Nil{}, None{}})
    case False{}:
      loaded(spare, old, Packed.advance(List.length(&2, R.Op, ops), 0), cap, R.replay.fresh(False{}, ops, xs, init, pos))

def replay.fresh(skip: Bool, +ops: List<&2, R.Op>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>,
    +count: U32, +cap: U32, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, stored: Ar.Sources(ops, old, xs)) ->
    {R.ar.cached.fresh(skip, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, prior}, ops, init, pos) ==
      fresh.result(skip, ops, old, spare, xs, cap, init, pos) : R.Ar}:
  match skip:
    case True{}:
      {==}
    case False{}:
      Ar.replay(ops, old, spare, xs, init, pos, 0, cap, None{}, stored)

def replay.known(+hit: U32, +ops: List<&2, R.Op>, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>,
    +count: U32, +cap: U32, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, winner: Winner(U32.is_eq(hit, 0), hit, old, xs),
    stored: Ar.Sources(ops, old, xs)) ->
    {R.ar.cached(False{}, hit, ops, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, prior}, init, pos, start, next) ==
      loaded(spare, old, Packed.advance(List.length(&2, R.Op, ops), 0), cap, R.replay.vm(False{}, hit, ops, R.Vm{xs, prior}, init, pos, start, next)) : R.Ar}:
  +none = U32.is_eq(hit, 0)
  +caps = R.replay.best(none, hit, xs, init, prior)
  %Equal.sym(Array<R.Th> & Maybe<&2, List<&2, Maybe<&2, U32>>>, R.ar.best.none(none, T.reify(R.Th, old), hit, init, prior),
      (T.reify(R.Th, old), caps), best(none, hit, old, xs, init, prior, winner)) :
    {R.ar.replay.best(_, T.reify(R.Th, spare), ops, cap, init, pos) ==
      loaded(spare, old, Packed.advance(List.length(&2, R.Op, ops), 0), cap, R.Vm{R.replay(ops, xs, init, pos), caps}) : R.Ar}
  Ar.replay(ops, old, spare, xs, init, pos, 0, cap, caps, stored)

def winner.source(+cs: List<&2, Maybe<&2, U32>>, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>, +count: U32,
    +size: {U32.to_nat(count) == Same.count(xs) : Nat}, fit: Scan.Source(U32.to_nat(count), cs), storage: Stored(old, xs)) ->
    Winner(U32.is_eq(R.sym.hit(True{}, Some{cs}), 0), R.sym.hit(True{}, Some{cs}), old, xs):
  (_, +at) = fit
  +i = R.sym.src(cs)
  +h = (i + 1 : U32)
  +n = U32.to_nat(i)
  +limit = U32.to_nat(count)
  +lt = N.lt_of_le_of_lt(1n+n, limit, L.pow2(32n), N.succ_le_of_lt(n, limit, at), L.u32_to_nat_lt(count))
  +step = Packed.add_one_nat(i, lt)
  %Equal.sym(Bool, U32.is_eq(h, 0), False{}, Scan.index.nonzero(i, h, step)) : Winner(_, h, old, xs)
  %Equal.sym(U32, (h - 1 : U32), i, Packed.sub_add_one.of(i, h, 1, step, {==})) : Ar.Source(U32.is_eq(_, R.seed.id()), _, old, xs)
  source(U32.is_eq(i, R.seed.id()), i, old, xs, Origin.bounded(U32.is_eq(i, R.seed.id()), Same.count(xs), i, (%size : N.lt(n, _); at)), storage)

def winner.scan(stop: Bool, m: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>, +count: U32,
    size: {U32.to_nat(count) == Same.count(xs) : Nat}, fit: Scan.Winner(U32.to_nat(count), stop, m), storage: Stored(old, xs)) ->
    Winner(U32.is_eq(R.sym.hit(stop, m), 0), R.sym.hit(stop, m), old, xs):
  match stop m:
    case False{} _:
      Unit{}
    case True{} None{}:
      match fit:
    case True{} Some{cs}:
      winner.source(cs, old, xs, count, size, fit, storage)

def hit(lr: R.Lr) -> U32:
  R.Lr{winner, _, _, _} = lr
  winner

def winner.close(sc: R.Sc, +slots: Nat, +old: T.Tree<R.Th>, +xs: List<&2, R.Th>, +count: U32, +prog: R.Trie<R.Inst>,
    +fuel: Nat, +c: U32, +done: Bool, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    fit: Scan.Valid(slots, U32.to_nat(count), sc), storage: Stored(old, xs)) ->
    Winner(U32.is_eq(hit(R.sym.close(sc, done, prog, fuel, slots, c)), 0), hit(R.sym.close(sc, done, prog, fuel, slots, c)), old, xs):
  R.Sc{+items, +m, +stop} = sc
  (_, winner) = fit
  +cx = {Some{Chr{c}} : Maybe<&2, Char>}
  +cap = R.sym.caps(slots, R.seed.id())
  %Equal.sym(R.Vm, R.run.close(R.Sc{items, m, stop}, prog, fuel, cap, None{}, 0, cx, cx),
      R.Vm{Learn.closed(fuel, prog, 0, c, m, items, cap), m}, Learn.close.off(fuel, prog, 0, c, m, items, cap)) :
    Winner(U32.is_eq(hit(R.sym.lr(R.sym.hit(stop, m), done || stop, _)), 0), hit(R.sym.lr(R.sym.hit(stop, m), done || stop, _)), old, xs)
  winner.scan(stop, m, old, xs, count, size, winner, storage)

def winner.learn(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +old: T.Tree<R.Th>, +count: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +size: {U32.to_nat(count) == Same.count(xs) : Nat}, storage: Stored(old, xs)) ->
    Winner(U32.is_eq(hit(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any)), 0), hit(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any)), old, xs):
  +n = Same.count(xs)
  fit : N.le(n, U32.to_nat(count)) = (%Equal.sym(Nat, U32.to_nat(count), n, size) : N.le(n, _); N.le_refl(n))
  +sc = R.scan(R.sym.ths(xs, slots, 0), prog, Some{Chr{c}}, any, R.Sc{Nil{}, R.sym.best(prior), False{}})
  winner.close(sc, slots, old, xs, count, prog, fuel, c, Learn.seen(prior), size, Scan.learned.valid(xs, slots, count, prog, c, any, prior, fit), storage)

def cached.result(lr: R.Lr, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +cap: U32,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) -> R.Ar:
  R.Lr{+win, +ops, _, fresh} = lr
  match fresh:
    case True{}:
      fresh.result(R.seed.skip(Nil{}, None{}, start, next), ops, old, spare, xs, cap, init, pos)
    case False{}:
      loaded(spare, old, Packed.advance(List.length(&2, R.Op, ops), 0), cap, R.replay.vm(False{}, win, ops, R.Vm{xs, prior}, init, pos, start, next))

def cached.run(lr: R.Lr, ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) -> R.Ar:
  R.Lr{win, ops, _, fresh} = lr
  R.ar.cached(fresh, win, ops, ar, init, pos, start, next)

def cached(lr: R.Lr, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +count: U32, +cap: U32,
    +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +next: Maybe<&2, Char>, winner: Winner(U32.is_eq(hit(lr), 0), hit(lr), old, xs), stored: Ar.Sources(Origin.ops(lr), old, xs)) ->
    {cached.run(lr, R.Ar{T.reify(R.Th, old), T.reify(R.Th, spare), count, cap, prior}, init, pos, start, next) ==
      cached.result(lr, old, spare, xs, cap, prior, init, pos, start, next) : R.Ar}:
  match lr:
    case R.Lr{_, ops, _, True{}}:
      replay.fresh(R.seed.skip(Nil{}, None{}, start, next), ops, old, spare, xs, count, cap, prior, init, pos, stored)
    case R.Lr{win, ops, _, False{}}:
      replay.known(win, ops, old, spare, xs, count, cap, prior, init, pos, start, next, winner, stored)

def sources.learn(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +old: T.Tree<R.Th>, +count: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +size: {U32.to_nat(count) == Same.count(xs) : Nat},
    +d: Nat, hd: N.lt(d, 32n), into: N.lt(L.pow2(d), L.pow2(32n)), shape: A.Shape(R.Th, d, old),
    room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)), code: C.Code(slots, prog)) ->
    Ar.Sources(Origin.ops(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any)), Ar.filled(xs, old, 0), xs):
  +st = {R.Vm{xs, prior} : R.Vm}
  +ops = Origin.ops(R.learn(st, c, prog, fuel, slots, any))
  +n = Same.count(xs)
  fit : N.le(n, U32.to_nat(count)) = (%Equal.sym(Nat, U32.to_nat(count), n, size) : N.le(n, _); N.le_refl(n))
  live : Origin.Sources(ops, n) = (%size : Origin.Sources(ops, _); Origin.learn(st, slots, count, prog, fuel, c, any, fit, code))
  sources(ops, xs, old, d, hd, into, shape, room, live)

def cached.learn(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat, +base: T.Tree<R.Th>,
    +spare: T.Tree<R.Th>, +count: U32, +cap: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +d: Nat,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    +size: {U32.to_nat(count) == Same.count(xs) : Nat}, +hd: N.lt(d, 32n), +into: N.lt(L.pow2(d), L.pow2(32n)),
    +shape: A.Shape(R.Th, d, base), +room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)), code: C.Code(slots, prog)) ->
    {cached.run(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any), loaded(base, spare, count, cap, R.Vm{xs, prior}), init, pos, start, next) ==
      cached.result(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any), Ar.filled(xs, base, 0), spare, xs, cap, prior, init, pos, start, next) : R.Ar}:
  +old = Ar.filled(xs, base, 0)
  +lr = R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any)
  cached(lr, old, spare, xs, count, cap, prior, init, pos, start, next,
    winner.learn(xs, prior, slots, old, count, prog, fuel, c, any, size, filled(xs, base, d, hd, into, shape, room)),
    sources.learn(xs, prior, slots, base, count, prog, fuel, c, any, size, d, hd, into, shape, room, code))
