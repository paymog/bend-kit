import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-buffer-proof.bend as Buffer
import ./capture-close-proof.bend as Close
import ./capture-fill-proof.bend as Fill
import ./capture-learn-proof.bend as Learn
import ./capture-origin-proof.bend as Origin
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def count(ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32) ->
    {Same.count(R.replay(ops, xs, init, pos)) == List.length(&2, R.Op, ops) : Nat}:
  match ops:
    case Nil{}:
      {==}
    case Con{R.Op{_, _, _}, tail}:
      Equal.cong(Nat, Nat, n => 1n+n, Same.count(R.replay(tail, xs, init, pos)), List.length(&2, R.Op, tail), count(tail, xs, init, pos))

def OfVm(-ar: R.Ar, st: R.Vm, +min: Nat) -> Type:
  R.Vm{xs, best} = st
  Reset.Loaded(ar, xs, best, min)

def move(-ar: R.Ar, -model: R.Ar, st: R.Vm, +min: Nat, eq: {ar == model : R.Ar}, ready: OfVm(model, st, min)) -> OfVm(ar, st, min):
  %Equal.sym(R.Ar, ar, model, eq) : OfVm(_, st, min)
  ready

def advance.count(+n: Nat, +cap: Nat, +m: Nat, +lim: Nat, global: N.le(lim, L.pow2(32n)),
    room: N.le(n, cap), into: N.lt(cap, lim), eq: {n == m : Nat}) ->
    {U32.to_nat(Packed.advance(n, 0)) == m : Nat}:
  +j = Nat.add(n, 0n)
  +zero = N.add_zero(n)
  fit : N.lt(j, lim) = (%Equal.sym(Nat, j, n, zero) : N.lt(_, lim); N.lt_of_le_of_lt(n, cap, lim, room, into))
  Equal.trans(Nat, U32.to_nat(Packed.advance(n, 0)), j, m, Packed.advance_nat(n, 0, lim, global, fit),
    Equal.trans(Nat, j, n, m, zero, eq))

def filled(+ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +d: Nat,
    +hd: N.lt(d, 32n), os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare),
    +room: N.le(List.length(&2, R.Op, ops), L.pow2(d))) ->
    OfVm(Buffer.loaded(spare, old, Packed.advance(List.length(&2, R.Op, ops), 0), U32.shln(1, d),
      R.Vm{R.replay(ops, xs, init, pos), best}), R.Vm{R.replay(ops, xs, init, pos), best}, L.pow2(d)):
  +out = R.replay(ops, xs, init, pos)
  +n = List.length(&2, R.Op, ops)
  +cap = L.pow2(d)
  +n_eq = Equal.sym(Nat, Same.count(out), n, count(ops, xs, init, pos))
  fits : N.le(Same.count(out), cap) = (%n_eq : N.le(_, cap); room)
  +index = Packed.advance(n, 0)
  size = advance.count(n, cap, Same.count(out), L.pow2(32n), N.le_refl(L.pow2(32n)), room, Field.pow2_lt(d, 32n, hd), n_eq)
  (d, (spare, (old, (index, ({==}, (hd, (fits, (size, (ss, (os, N.le_refl(cap)))))))))))

def empty(+old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +d: Nat, hd: N.lt(d, 32n),
    os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare)) ->
    Reset.Loaded(Buffer.loaded(old, spare, 0, U32.shln(1, d), R.Vm{Nil{}, None{}}), Nil{}, None{}, L.pow2(d)):
  +cap = L.pow2(d)
  (d, (old, (spare, (0, ({==}, (hd, (N.zero_le(cap), ({==}, (os, (ss, N.le_refl(cap)))))))))))

def fresh(skip: Bool, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +d: Nat, hd: N.lt(d, 32n),
    os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare), room: N.le(List.length(&2, R.Op, ops), L.pow2(d))) ->
    OfVm(Buffer.fresh.result(skip, ops, old, spare, xs, U32.shln(1, d), init, pos), R.replay.fresh(skip, ops, xs, init, pos), L.pow2(d)):
  match skip:
    case True{}:
      empty(old, spare, d, hd, os, ss)
    case False{}:
      filled(ops, xs, None{}, init, pos, old, spare, d, hd, os, ss, room)

def result(lr: R.Lr, +xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    +old: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +d: Nat, hd: N.lt(d, 32n),
    os: A.Shape(R.Th, d, old), ss: A.Shape(R.Th, d, spare), room: N.le(List.length(&2, R.Op, Origin.ops(lr)), L.pow2(d))) ->
    OfVm(Buffer.cached.result(lr, old, spare, xs, U32.shln(1, d), prior, init, pos, start, next),
      Learn.replay.lr(lr, R.Vm{xs, prior}, init, pos, start, next), L.pow2(d)):
  match lr:
    case R.Lr{_, +ops, _, True{}}:
      fresh(R.seed.skip(Nil{}, None{}, start, next), ops, xs, init, pos, old, spare, d, hd, os, ss, room)
    case R.Lr{+hit, +ops, _, False{}}:
      filled(ops, xs, R.replay.best(U32.is_eq(hit, 0), hit, xs, init, prior), init, pos, old, spare, d, hd, os, ss, room)

# The old prefix supplies the ordered capture sources. The replay certificate
# then describes the new prefix, whether the transition fills or clears it.
def learned(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +slots: Nat,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +count: U32, +d: Nat,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +hd: N.lt(d, 32n),
    +os: A.Shape(R.Th, d, base), ss: A.Shape(R.Th, d, spare), size: {U32.to_nat(count) == Same.count(xs) : Nat},
    room: N.le(Same.count(xs), L.pow2(d)), code: Close.Code(slots, prog),
    outs: N.le(List.length(&2, R.Op, Origin.ops(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any))), L.pow2(d))) ->
    OfVm(Buffer.cached.run(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any),
      Buffer.loaded(base, spare, count, U32.shln(1, d), R.Vm{xs, prior}), init, pos, start, next),
      Learn.replay.lr(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any), R.Vm{xs, prior}, init, pos, start, next), L.pow2(d)):
  +cap = U32.shln(1, d)
  +st = {R.Vm{xs, prior} : R.Vm}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  +old = Ar.filled(xs, base, 0)
  move(Buffer.cached.run(lr, Buffer.loaded(base, spare, count, cap, st), init, pos, start, next),
    Buffer.cached.result(lr, old, spare, xs, cap, prior, init, pos, start, next), Learn.replay.lr(lr, st, init, pos, start, next), L.pow2(d),
    Buffer.cached.learn(xs, prior, slots, base, spare, count, cap, prog, fuel, c, any, d, init, pos, start, next, size, hd,
      Field.pow2_lt(d, 32n, hd), os, room, code),
    result(lr, xs, prior, init, pos, start, next, old, spare, d, hd, Fill.filled.shape(xs, d, base, 0, os), ss, outs))
