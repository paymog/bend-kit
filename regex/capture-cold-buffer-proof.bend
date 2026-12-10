import Base
import ./regex.bend as R
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-cell-proof.bend as Cell
import ./capture-buffer-proof.bend as Buffer
import ./capture-frontier-proof.bend as Frontier
import ./capture-learn-proof.bend as Learn
import ./capture-origin-proof.bend as Origin
import ./capture-reset-proof.bend as Reset
import ./capture-warm-buffer-proof.bend as Warm
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fresh(lr: R.Lr) -> Bool:
  R.Lr{_, _, _, flag} = lr
  flag

# Only a pruned fresh transition cannot use the frontier loaded by the reset.
def Pruned(skip: Bool, +ops: List<&2, R.Op>, +min: Nat) -> Data:
  match skip:
    case False{}:
      Unit
    case True{}:
      N.le(List.length(&2, R.Op, ops), min)

def Prior(fresh: Bool, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +ops: List<&2, R.Op>, +min: Nat) -> Data:
  Pruned(fresh && R.seed.skip(Nil{}, None{}, start, next), ops, min)

def no.start(lr: R.Lr, next: Maybe<&2, Char>, +min: Nat) -> Prior(fresh(lr), None{}, next, Origin.ops(lr), min):
  match lr next:
    case R.Lr{_, _, _, False{}} _:
      Unit{}
    case R.Lr{_, _, _, True{}} None{}:
      Unit{}
    case R.Lr{_, _, _, True{}} Some{Chr{_}}:
      Unit{}

def room.fresh(skip: Bool, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +min: Nat, +cap: Nat,
    prior: Pruned(skip, ops, min), old: N.le(min, cap), loaded: N.le(Frontier.count(R.replay.fresh(skip, ops, xs, init, pos)), cap)) ->
    N.le(List.length(&2, R.Op, ops), cap):
  match skip:
    case False{}:
      %Warm.count(ops, xs, init, pos) : N.le(_, cap)
      loaded
    case True{}:
      N.le_trans(List.length(&2, R.Op, ops), min, cap, prior, old)

def room(lr: R.Lr, st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    +min: Nat, +cap: Nat, prior: Prior(fresh(lr), start, next, Origin.ops(lr), min), old: N.le(min, cap),
    loaded: N.le(Frontier.count(Learn.replay.lr(lr, st, init, pos, start, next)), cap)) -> N.le(List.length(&2, R.Op, Origin.ops(lr)), cap):
  match lr st:
    case R.Lr{_, +ops, _, True{}} R.Vm{xs, _}:
      +skip = R.seed.skip(Nil{}, None{}, start, next)
      room.fresh(skip, ops, xs, init, pos, min, cap, prior, old, loaded)
    case R.Lr{_, +ops, _, False{}} R.Vm{xs, _}:
      %Warm.count(ops, xs, init, pos) : N.le(_, cap)
      loaded

def capacity(ar: R.Ar) -> Nat:
  R.Ar{_, _, _, cap, _} = ar
  U32.to_nat(cap)

def installed(+lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    -ar: R.Ar, +min: Nat, +src: U32, +dst: U32, out: R.Vm,
    exact: {Learn.replay.lr(lr, st, init, pos, start, next) == out : R.Vm},
    prior: Prior(fresh(lr), start, next, Origin.ops(lr), min), loaded: Warm.OfVm(ar, out, min)) ->
    Capacity.Fits(Cell.entry.of(lr, R.vm.key(st), src, dst), capacity(ar)):
  R.Vm{+xs, +best} = out
  (+d, (+a, (+b, (+n, (same, (hd, (live, (_, (_, (_, old)))))))))) = loaded
  +tr = Cell.entry.of(lr, R.vm.key(st), src, dst)
  %Equal.sym(R.Ar, ar, Buffer.loaded(a, b, n, U32.shln(1, d), R.Vm{xs, best}), same) : Capacity.Fits(tr, capacity(_))
  %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : Capacity.Fits(tr, _)
  +frontier : N.le(Frontier.count(Learn.replay.lr(lr, st, init, pos, start, next)), L.pow2(d)) =
    (%Equal.sym(R.Vm, Learn.replay.lr(lr, st, init, pos, start, next), R.Vm{xs, best}, exact) : N.le(Frontier.count(_), L.pow2(d)); live)
  Capacity.learned(lr, R.vm.key(st), src, dst, L.pow2(d), room(lr, st, init, pos, start, next, min, L.pow2(d), prior, old, frontier))
