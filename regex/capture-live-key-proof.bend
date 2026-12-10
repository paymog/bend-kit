import Base
import ./regex.bend as R
import ./capture-cache-cell-proof.bend as Cell
import ./capture-frontier-proof.bend as Frontier
import ./capture-fresh-proof.bend as Fresh
import ./capture-learn-proof.bend as Learn
import ./capture-seed-cover-proof.bend as Seed
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def fresh.live(skip: Bool, +lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +d: U32,
    fresh: {Fresh.flag(lr) == True{} : Bool}, which: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == skip : Bool},
    live: N.lt(0n, Frontier.count(Learn.replay.lr(lr, st, init, pos, start, Some{Chr{d}})))) ->
    {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool}:
  match skip:
    case False{}:
      which
    case True{}:
      Empty.absurd({R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == False{} : Bool},
        B.false_ne_true()((%Cell.replay.empty(lr, st, init, pos, start, d, fresh, which) : N.lt(0n, Frontier.count(_)); live)))

# An empty pruned replay can have a different key, but the idle loop never
# consumes that key. Every replay with live threads names the interned row.
def live.if(fresh: Bool, +st: R.Vm, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, fit: N.le(Learn.vm.count(st), U32.to_nat(last)),
    flag: {Fresh.flag(R.learn(st, c, prog, fuel, slots, any)) == fresh : Bool},
    live: N.lt(0n, Frontier.count(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}})))) ->
    {R.vm.key(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}})) ==
      Learn.key(R.learn(st, c, prog, fuel, slots, any)) : R.Sk}:
  match fresh:
    case False{}:
      +lr = R.learn(st, c, prog, fuel, slots, any)
      %Equal.sym(R.Vm, Learn.replay.lr(lr, st, init, pos, start, Some{Chr{d}}), Learn.replay.lr(lr, st, init, pos, None{}, Some{Chr{c}}),
        Seed.ordinary.context(lr, st, init, pos, start, c, d, flag)) : {R.vm.key(_) == Learn.key(lr) : R.Sk}
      Learn.step.key(st, slots, last, prog, fuel, c, c, pos, init, None{}, any, fit, {==})
    case True{}:
      +lr = R.learn(st, c, prog, fuel, slots, any)
      +skip = R.seed.skip(Nil{}, None{}, start, Some{Chr{d}})
      Learn.step.key(st, slots, last, prog, fuel, c, d, pos, init, start, any, fit, fresh.live(skip, lr, st, init, pos, start, d, flag, {==}, live))

def live(+st: R.Vm, +slots: Nat, +last: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +d: U32, +pos: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, fit: N.le(Learn.vm.count(st), U32.to_nat(last)),
    nonempty: N.lt(0n, Frontier.count(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}})))) ->
    {R.vm.key(Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, pos, start, Some{Chr{d}})) ==
      Learn.key(R.learn(st, c, prog, fuel, slots, any)) : R.Sk}:
  live.if(Fresh.flag(R.learn(st, c, prog, fuel, slots, any)), st, slots, last, prog, fuel, c, d, pos, init, start, any, fit, {==}, nonempty)
