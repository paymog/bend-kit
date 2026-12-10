import Base
import ./regex.bend as R
import ./capture-learn-proof.bend as Learn
import ./capture-same-proof.bend as Same
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Fresh(fresh: Bool, +ops: List<&2, R.Op>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  match fresh:
    case False{}:
      Unit
    case True{}:
      +Sigma<{prior == None{} : Maybe<&2, List<&2, Maybe<&2, U32>>>}, _ => {R.sym.fresh(ops) == True{} : Bool}>

def live(lr: R.Lr, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> Data:
  R.Lr{_, ops, _, fresh} = lr
  Fresh(fresh, ops, prior)

def pending(fresh: Bool, stop: Bool, prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +ops: List<&2, R.Op>,
    exact: {R.sym.fresh(ops) == fresh : Bool}) -> Fresh(Bool.not(Learn.seen(prior) || stop) && fresh, ops, prior):
  match fresh stop prior:
    case False{} False{} None{}:
      Unit{}
    case False{} False{} Some{_}:
      Unit{}
    case False{} True{} None{}:
      Unit{}
    case False{} True{} Some{_}:
      Unit{}
    case True{} False{} None{}:
      ({==}, exact)
    case True{} False{} Some{_}:
      Unit{}
    case True{} True{} None{}:
      Unit{}
    case True{} True{} Some{_}:
      Unit{}

def make(+hit: U32, +stop: Bool, v: R.Vm, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> live(R.sym.lr(hit, Learn.seen(prior) || stop, v), prior):
  R.Vm{ths, _} = v
  +ops = R.sym.outs(ths)
  pending(R.sym.fresh(ops), stop, prior, ops, {==})

def from.scan(sc: R.Sc, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +c: U32) ->
    live(R.sym.close(sc, Learn.seen(prior), prog, fuel, slots, c), prior):
  R.Sc{+items, +m, +stop} = sc
  +ctx = {Some{Chr{c}} : Maybe<&2, Char>}
  +cap = R.sym.caps(slots, R.seed.id())
  make(R.sym.hit(stop, m), stop, R.run.close(R.Sc{items, m, stop}, prog, fuel, cap, None{}, 0, ctx, ctx), prior)

def learned(+xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +c: U32, +any: Bool) ->
    live(R.learn(R.Vm{xs, prior}, c, prog, fuel, slots, any), prior):
  from.scan(R.scan(R.sym.ths(xs, slots, 0), prog, Some{Chr{c}}, any, R.Sc{Nil{}, R.sym.best(prior), False{}}), prior, prog, fuel, slots, c)

def contradiction(+src: U32, first: {U32.is_eq(src, 0) == True{} : Bool}, seed: {U32.is_eq(src, R.seed.id()) == True{} : Bool}) -> Empty:
  B.false_ne_true()((%Word.eq.word(src, 0, first) : {U32.is_eq(_, R.seed.id()) == True{} : Bool}; seed))

def fresh.contradiction(+src: U32, +pc: U32, +tail: List<&2, R.Op>, +head: R.Th, +rest: List<&2, R.Th>,
    zero: {R.ops.same(R.Op{src, pc, Nil{}} <> tail, head <> rest, 0) == True{} : Bool},
    all: {R.sym.fresh(R.Op{src, pc, Nil{}} <> tail) == True{} : Bool}) -> Empty:
  R.Th{+old, _} = head
  +match0 = U32.is_eq(src, 0)
  +is_seed = U32.is_eq(src, R.seed.id())
  +e = B.eq_true_of_and_left(match0 && U32.is_eq(pc, old), R.ops.same(tail, rest, 1), zero)
  +first = B.eq_true_of_and_left(match0, U32.is_eq(pc, old), e)
  +seed = B.eq_true_of_and_left(is_seed, R.sym.fresh(tail), all)
  contradiction(src, first, seed)

def skip.same(ops: List<&2, R.Op>, xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    same: {R.ops.same(ops, xs, 0) == True{} : Bool}, fresh: {R.sym.fresh(ops) == True{} : Bool}) ->
    {R.replay.fresh(True{}, ops, xs, init, pos) == R.Vm{xs, None{}} : R.Vm}:
  match ops xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{R.Th{+pc, +caps}, +t}:
      Empty.absurd({R.Vm{Nil{}, None{}} == R.Vm{R.Th{pc, caps} <> t, None{}} : R.Vm}, B.false_ne_true()(same))
    case Con{_, _} Nil{}:
      {==}
    case Con{R.Op{src, pc, Nil{}}, tail} Con{R.Th{+old, +caps}, +t}:
      +h = {R.Th{old, caps} : R.Th}
      Empty.absurd({R.Vm{Nil{}, None{}} == R.Vm{h <> t, None{}} : R.Vm}, fresh.contradiction(src, pc, tail, h, t, same, fresh))
    case Con{R.Op{_, _, Con{_, _}}, _} Con{R.Th{+pc, +caps}, +t}:
      Empty.absurd({R.Vm{Nil{}, None{}} == R.Vm{R.Th{pc, caps} <> t, None{}} : R.Vm}, B.false_ne_true()(same))

def replay.fresh(skip: Bool, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +last: U32,
    last_eq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    same: {R.ops.same(ops, xs, 0) == True{} : Bool}, fresh: {R.sym.fresh(ops) == True{} : Bool}) ->
    {R.replay.fresh(skip, ops, xs, init, pos) == R.Vm{xs, None{}} : R.Vm}:
  match skip:
    case False{}:
      Equal.cong(List<&2, R.Th>, R.Vm, ths => R.Vm{ths, None{}}, R.replay(ops, xs, init, pos), xs, Same.same(xs, ops, init, pos, last, last_eq, fit, same))
    case True{}:
      skip.same(ops, xs, init, pos, same, fresh)

def replay(fresh: Bool, +hit: U32, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +last: U32,
    last_eq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)),
    no_hit: {U32.is_eq(hit, 0) == True{} : Bool}, same: {R.ops.same(ops, xs, 0) == True{} : Bool}, valid: Fresh(fresh, ops, prior)) ->
    {R.replay.vm(fresh, hit, ops, R.Vm{xs, prior}, init, pos, start, next) == R.Vm{xs, prior} : R.Vm}:
  match fresh:
    case False{}:
      %Equal.sym(Bool, U32.is_eq(hit, 0), True{}, no_hit) :
        {R.Vm{R.replay(ops, xs, init, pos), R.replay.best(_, hit, xs, init, prior)} == R.Vm{xs, prior} : R.Vm}
      Equal.cong(List<&2, R.Th>, R.Vm, ths => R.Vm{ths, prior}, R.replay(ops, xs, init, pos), xs, Same.same(xs, ops, init, pos, last, last_eq, fit, same))
    case True{}:
      (none, all) = valid
      %Equal.sym(Maybe<&2, List<&2, Maybe<&2, U32>>>, prior, None{}, none) :
        {R.replay.fresh(R.seed.skip(Nil{}, None{}, start, next), ops, xs, init, pos) == R.Vm{xs, _} : R.Vm}
      replay.fresh(R.seed.skip(Nil{}, None{}, start, next), ops, xs, init, pos, last, last_eq, fit, same, all)

def flag(lr: R.Lr, +old: U32, +id: U32, +ths: List<&2, R.Th>) -> Bool:
  R.Lr{win, ops, _, _} = lr
  U32.is_eq(id, old) && U32.is_eq(win, 0) && R.ops.same(ops, ths, 0)

def selected(lr: R.Lr, +old: U32, +id: U32, +ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +last: U32,
    valid: live(lr, prior), +same: {flag(lr, old, id, ths) == True{} : Bool}, last_eq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(ths), U32.to_nat(last))) ->
    {Learn.replay.lr(lr, R.Vm{ths, prior}, init, pos, start, next) == R.Vm{ths, prior} : R.Vm}:
  R.Lr{+win, +ops, _, fresh} = lr
  +i = U32.is_eq(id, old)
  +h = U32.is_eq(win, 0)
  +s = R.ops.same(ops, ths, 0)
  +unchanged = B.eq_true_of_and_left(i && h, s, same)
  replay(fresh, win, ops, ths, prior, init, pos, start, next, last, last_eq, fit,
    B.eq_true_of_and_right(i, h, unchanged), B.eq_true_of_and_right(i && h, s, same), valid)

# The learner's actual identity flag is safe for either seed decision.
def learn.same(+ths: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>, +old: U32, +id: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +c: U32, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +last: U32, last_eq: {last == R.seed.id() : U32},
    same: {flag(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), old, id, ths) == True{} : Bool}, fit: N.le(Same.count(ths), U32.to_nat(last))) ->
    {Learn.replay.lr(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), R.Vm{ths, prior}, init, pos, start, next) == R.Vm{ths, prior} : R.Vm}:
  selected(R.learn(R.Vm{ths, prior}, c, prog, fuel, slots, any), old, id, ths, prior, init, pos, start, next, last,
    learned(ths, prior, prog, fuel, slots, c, any), same, last_eq, fit)

def id.equal(lr: R.Lr, +old: U32, +id: U32, +xs: List<&2, R.Th>,
    same: {flag(lr, old, id, xs) == True{} : Bool}) -> {id == old : U32}:
  R.Lr{win, ops, _, _} = lr
  +i = U32.is_eq(id, old)
  +h = U32.is_eq(win, 0)
  Word.eq.word(id, old, B.eq_true_of_and_left(i, h, B.eq_true_of_and_left(i && h, R.ops.same(ops, xs, 0), same)))

def store(lr: R.Lr, ik: R.Ik, a: Array<U32>, table: Array<R.Tr>, +idx: U32, +old: U32, +j: U32, +d: R.Dc,
    st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> R.Rq:
  R.Lr{hit, ops, _, fresh} = lr
  R.rq.store(ik, a, table, idx, old, hit, ops, fresh, j, d, st, init, start)

def store.same(lr: R.Lr, -a: Array<U32>, -table: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +id: U32, +idx: U32,
    +old: U32, +j: U32, +d: R.Dc, +xs: List<&2, R.Th>, +prior: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, valid: live(lr, prior),
    +same: {flag(lr, old, id, xs) == True{} : Bool}, last_eq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last))) ->
    {store(lr, R.Ik{keys, n, id}, a, table, idx, old, j, d, R.Vm{xs, prior}, init, start) ==
      R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, old, j, d, R.Vm{xs, prior}, True{}} : R.Rq}:
  R.Lr{+win, +ops, +key, +fresh} = lr
  +lr0 = {R.Lr{win, ops, key, fresh} : R.Lr}
  +v = {R.Vm{xs, prior} : R.Vm}
  +flag0 = flag(lr0, old, id, xs)
  %Equal.sym(Bool, flag0, True{}, same) :
    {R.Rq{a, Array.set(R.Tr, table, idx, R.tr.of(_, id, win, ops, fresh)), keys, n, id, j, d,
      Learn.replay.lr(lr0, v, init, j, start, R.Dc.char(d)), _} ==
      R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, old, j, d, v, True{}} : R.Rq}
  %Equal.sym(R.Vm, Learn.replay.lr(lr0, v, init, j, start, R.Dc.char(d)), v,
      selected(lr0, old, id, xs, prior, init, j, start, R.Dc.char(d), last, valid, same, last_eq, fit)) :
    {R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, id, j, d, _, True{}} ==
      R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, old, j, d, v, True{}} : R.Rq}
  %Equal.sym(U32, id, old, id.equal(lr0, old, id, xs, same)) :
    {R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, _, j, d, v, True{}} ==
      R.Rq{a, Array.set(R.Tr, table, idx, R.TrSame{}), keys, n, old, j, d, v, True{}} : R.Rq}
  {==}

