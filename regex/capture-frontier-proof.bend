import Base
import ./regex.bend as R
import ./capture-origin-proof.bend as Origin
import ./capture-same-proof.bend as Same
import ./capture-warm-buffer-proof.bend as Warm
import bend-mathlib@0.8.0.0/nat.bend as N

def count(st: R.Vm) -> Nat:
  R.Vm{xs, _} = st
  Same.count(xs)

def count.out(st: R.Cl) -> Nat:
  R.Cl{_, _, xs} = st
  Same.count(xs)

def reverse(xs: List<&2, R.Th>, +acc: List<&2, R.Th>) ->
    {Same.count(List.reverse.go(&2, R.Th, xs, acc)) == Nat.add(Same.count(xs), Same.count(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +tail}:
      +n = Same.count(tail)
      +m = Same.count(acc)
      Equal.trans(Nat, Same.count(List.reverse.go(&2, R.Th, tail, x <> acc)), Nat.add(n, 1n+m), 1n+Nat.add(n, m),
        reverse(tail, x <> acc), N.add_succ(n, m))

def reversed(+xs: List<&2, R.Th>) -> {Same.count(List.reverse(&2, R.Th, xs)) == Same.count(xs) : Nat}:
  Equal.trans(Nat, Same.count(List.reverse(&2, R.Th, xs)), Nat.add(Same.count(xs), 0n), Same.count(xs), reverse(xs, Nil{}), N.add_zero(Same.count(xs)))

def stays(+n: Nat) -> N.le(n, 1n+n):
  N.le_of_lt(n, 1n+n, N.lt_succ_self(n))

def assertion(ok: Bool, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>) ->
    N.le(count.out(R.close.assert(ok, pc, caps, todo, seen, out)), 1n+Same.count(out)):
  match ok:
    case True{}:
      stays(Same.count(out))
    case False{}:
      stays(Same.count(out))

def instruction(i: Maybe<&2, R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    N.le(count.out(R.close.inst(i, pc, caps, todo, seen, out, pos, prev, next)), 1n+Same.count(out)):
  match i:
    case Some{R.IAssert{k}}:
      assertion(R.assert.ok(k, prev, next), pc, caps, todo, seen, out)
    case Some{R.ISet{_, _}}:
      N.le_refl(1n+Same.count(out))
    case Some{R.IMatch{}}:
      N.le_refl(1n+Same.count(out))
    case Some{R.ISave{_}}:
      stays(Same.count(out))
    case Some{R.IJmp{_}}:
      stays(Same.count(out))
    case Some{R.ISplit{_, _}}:
      stays(Same.count(out))
    case None{}:
      stays(Same.count(out))

def looked(hit: Bool, +prog: R.Trie<R.Inst>, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>,
    +out: List<&2, R.Th>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    N.le(count.out(R.close.seen(hit, prog, pc, caps, todo, seen, out, pos, prev, next)), 1n+Same.count(out)):
  match hit:
    case True{}:
      stays(Same.count(out))
    case False{}:
      instruction(R.trie.at(R.Inst, prog, pc), pc, caps, todo, R.trie.set(Unit, seen, pc, Unit{}), out, pos, prev, next)

def step(th: R.Th, +todo: List<&2, R.Th>, +seen: R.Trie<Unit>, +out: List<&2, R.Th>,
    +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    N.le(count.out(R.close.step(th, todo, seen, out, prog, pos, prev, next)), 1n+Same.count(out)):
  R.Th{+pc, caps} = th
  looked(Maybe.is_some(&2, Unit, R.trie.at(Unit, seen, pc)), prog, pc, caps, todo, seen, out, pos, prev, next)

def finish(+f: Nat, +xs: List<&2, R.Th>) -> N.le(Same.count(List.reverse(&2, R.Th, xs)), Nat.add(f, Same.count(xs))):
  +n = Same.count(xs)
  %Equal.sym(Nat, Same.count(List.reverse(&2, R.Th, xs)), n, reversed(xs)) : N.le(_, Nat.add(f, n))
  %N.add_comm(n, f) : N.le(n, _)
  N.le_add_right(n, f)

# Each consumed unit of closure fuel can add at most one waiting thread.
def close(fuel: Nat, +prog: R.Trie<R.Inst>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, +st: R.Cl) ->
    N.le(Same.count(R.close(fuel, prog, pos, prev, next, st)), Nat.add(fuel, count.out(st))):
  match fuel st:
    case 0n R.Cl{_, _, out}:
      finish(0n, out)
    case 1n++f R.Cl{Nil{}, _, out}:
      finish(1n+f, out)
    case 1n++f R.Cl{Con{+th, +todo}, +seen, +out}:
      +advance = R.close.step(th, todo, seen, out, prog, pos, prev, next)
      +n = Same.count(out)
      +m = count.out(advance)
      +got = Same.count(R.close(f, prog, pos, prev, next, advance))
      %N.add_succ(f, n) : N.le(got, _)
      N.le_trans(got, Nat.add(f, m), Nat.add(f, 1n+n), close(f, prog, pos, prev, next, advance),
        N.add_le_add_left(m, 1n+n, f, step(th, todo, seen, out, prog, pos, prev, next)))

def seeded(skip: Bool, +items: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) ->
    N.le(count(R.run.seed(skip, items, best, prog, fuel, init, pos, prev, next)), fuel):
  match skip:
    case True{}:
      N.zero_le(fuel)
    case False{}:
      +init0 = {R.Cl{R.seed(best, List.reverse(&2, R.Th, items), init), R.TTip{}, Nil{}} : R.Cl}
      +closed = Same.count(R.close(fuel, prog, pos, prev, next, init0))
      %N.add_zero(fuel) : N.le(closed, _)
      close(fuel, prog, pos, prev, next, init0)

def reopened(sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +pos: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>) -> N.le(count(R.run.close(sc, prog, fuel, init, start, pos, prev, next)), fuel):
  R.Sc{+items, +best, _} = sc
  seeded(R.seed.skip(items, best, start, next), items, best, prog, fuel, init, pos, prev, next)

def real(st: R.Vm, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +any: Bool, +pos: U32, +c: Char, +next: Maybe<&2, Char>) -> N.le(count(R.run.step(st, prog, fuel, init, start, any, pos, c, next)), fuel):
  R.Vm{xs, best} = st
  reopened(R.scan(xs, prog, Some{c}, any, R.Sc{Nil{}, best, False{}}), prog, fuel, init, start, pos, Some{c}, next)

def ops.count(xs: List<&2, R.Th>) -> {List.length(&2, R.Op, R.sym.outs(xs)) == Same.count(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{_, _}, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, R.Op, R.sym.outs(t)), Same.count(t), ops.count(t))

def symbolic.count(+hit: U32, +done: Bool, st: R.Vm) -> {List.length(&2, R.Op, Origin.ops(R.sym.lr(hit, done, st))) == count(st) : Nat}:
  R.Vm{xs, _} = st
  ops.count(xs)

def symbolic(sc: R.Sc, +done: Bool, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +c: U32) ->
    N.le(List.length(&2, R.Op, Origin.ops(R.sym.close(sc, done, prog, fuel, slots, c))), fuel):
  R.Sc{+items, +best, +stop} = sc
  +s = {R.Sc{items, best, stop} : R.Sc}
  +seed = R.sym.caps(slots, R.seed.id())
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  +opened = R.run.close(s, prog, fuel, seed, None{}, 0, ctx, ctx)
  %Equal.sym(Nat, List.length(&2, R.Op, Origin.ops(R.sym.lr(R.sym.hit(stop, best), done || stop, opened))), count(opened),
    symbolic.count(R.sym.hit(stop, best), done || stop, opened)) : N.le(_, fuel)
  reopened(s, prog, fuel, seed, None{}, 0, ctx, ctx)

def learn(st: R.Vm, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +c: U32, +any: Bool) ->
    N.le(List.length(&2, R.Op, Origin.ops(R.learn(st, c, prog, fuel, slots, any))), fuel):
  R.Vm{xs, +best} = st
  symbolic(R.scan(R.sym.ths(xs, slots, 0), prog, Some{Chr{c}}, any, R.Sc{Nil{}, R.sym.best(best), False{}}),
    Maybe.is_some(&2, List<&2, Maybe<&2, U32>>, best), prog, fuel, slots, c)

def replay.count(+ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +fuel: Nat,
    fit: N.le(List.length(&2, R.Op, ops), fuel)) -> N.le(Same.count(R.replay(ops, xs, init, pos)), fuel):
  %Equal.sym(Nat, Same.count(R.replay(ops, xs, init, pos)), List.length(&2, R.Op, ops), Warm.count(ops, xs, init, pos)) : N.le(_, fuel)
  fit

def replay.fresh(skip: Bool, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +fuel: Nat,
    fit: N.le(List.length(&2, R.Op, ops), fuel)) -> N.le(count(R.replay.fresh(skip, ops, xs, init, pos)), fuel):
  match skip:
    case True{}:
      N.zero_le(fuel)
    case False{}:
      replay.count(ops, xs, init, pos, fuel, fit)

def replay(fresh: Bool, +hit: U32, +ops: List<&2, R.Op>, st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +fuel: Nat, fit: N.le(List.length(&2, R.Op, ops), fuel)) ->
    N.le(count(R.replay.vm(fresh, hit, ops, st, init, pos, start, next)), fuel):
  match fresh:
    case True{}:
      R.Vm{xs, _} = st
      replay.fresh(R.seed.skip(Nil{}, None{}, start, next), ops, xs, init, pos, fuel, fit)
    case False{}:
      R.Vm{xs, _} = st
      replay.count(ops, xs, init, pos, fuel, fit)

def state(r: R.Rb) -> R.Vm:
  R.Rb{_, _, _, st} = r
  st

def at(r: Array<U32> & Maybe<&2, Char>, +k: U32, +d: R.Dc, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    N.le(count(state(R.rb.seed.at(r, k, d, prog, fuel, init, start))), fuel):
  (_, prev) = r
  reopened(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, k, prev, R.Dc.char(d))

def packed.seed(r: Array<U32> & R.Dc, +k: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    N.le(count(state(R.rb.seed(r, k, prog, fuel, init, start))), fuel):
  (a, d) = r
  at(R.prev.at(a, k), k, d, prog, fuel, init, start)

def packed.step(r: Array<U32> & R.Dc, +j: U32, +st: R.Vm, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool) ->
    N.le(count(state(R.rb.step(r, j, st, c, prog, fuel, init, start, any))), fuel):
  (_, d) = r
  real(st, prog, fuel, init, start, any, j, Chr{c}, R.Dc.char(d))

def packed.skip(r: Array<U32> & U32, +len: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    N.le(count(state(R.rb.skip(r, len, prog, fuel, init, start))), fuel):
  (a, +k) = r
  packed.seed(R.dec(a, len, k), k, prog, fuel, init, start)

def packed.idle(asc: Maybe<&2, R.Asc>, a: Array<U32>, +len: U32, +j: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool) ->
    N.le(count(state(R.rb.idle(asc, a, len, j, c, prog, fuel, init, start, any))), fuel):
  match asc:
    case None{}:
      packed.step(R.dec(a, len, j), j, R.Vm{Nil{}, None{}}, c, prog, fuel, init, start, any)
    case Some{m}:
      packed.skip(R.skip.from(a, len, j, m), len, prog, fuel, init, start)
