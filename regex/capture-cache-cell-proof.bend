import Base
import ./regex.bend as R
import ./capture-identity-proof.bend as Id
import ./capture-learn-proof.bend as Learn
import ./capture-same-proof.bend as Same
import ./capture-spin-proof.bend as Spin
import ./capture-close-proof.bend as Close
import ./dfa-search-proof.bend as Search
import ./capture-fresh-proof.bend as Fresh
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

# Only the ordered PCs, not the concrete captures, enter the identity test.
def ops.key(ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +i: U32) ->
    {R.ops.same(ops, xs, i) == R.ops.same(ops, Learn.symbolic(R.vm.pcs(xs), 0n, i), i) : Bool}:
  match ops xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{R.Th{_, _}, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{R.Op{+src, +pc, +saves}, +tail} Con{R.Th{+old, _}, +rest}:
      +p = R.op.same(saves, src, pc, i, old)
      +j = (i + 1 : U32)
      Equal.cong(Bool, Bool, b => p && b, R.ops.same(tail, rest, j),
        R.ops.same(tail, Learn.symbolic(R.vm.pcs(rest), 0n, j), j), ops.key(tail, rest, j))

def flag(lr: R.Lr, key: R.Sk, +row: U32, +dst: U32) -> Bool:
  R.Sk{pcs, _} = key
  Id.flag(lr, row, dst, Learn.symbolic(pcs, 0n, 0))

def flag.key(lr: R.Lr, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +row: U32, +dst: U32) ->
    {Id.flag(lr, row, dst, xs) == flag(lr, R.vm.key(R.Vm{xs, best}), row, dst) : Bool}:
  R.Lr{+hit, +ops, _, _} = lr
  +h = U32.is_eq(dst, row) && U32.is_eq(hit, 0)
  Equal.cong(Bool, Bool, b => h && b, R.ops.same(ops, xs, 0), R.ops.same(ops, Learn.symbolic(R.vm.pcs(xs), 0n, 0), 0), ops.key(ops, xs, 0))

def entry.of(lr: R.Lr, key: R.Sk, +row: U32, +dst: U32) -> R.Tr:
  R.Lr{+hit, +ops, +next, +fresh} = lr
  R.tr.of(flag(R.Lr{hit, ops, next, fresh}, key, row, dst), dst, hit, ops, fresh)

def entry(+key: R.Sk, +row: U32, +dst: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool) -> R.Tr:
  entry.of(Learn.from.key(key, c, prog, fuel, slots, any), key, row, dst)

def same.flag(same: Bool, +dst: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool,
    e: {R.tr.of(same, dst, hit, ops, fresh) == R.TrSame{} : R.Tr}) -> {same == True{} : Bool}:
  match same:
    case True{}:
      {==}
    case False{}:
      +bad : Empty = (%Equal.sym(R.Tr, R.Tr{dst, hit, ops, fresh}, R.TrSame{}, e) : Spin.IsSame(_); Unit{})
      Empty.absurd({False{} == True{} : Bool}, bad)

def same.of(lr: R.Lr, +key: R.Sk, +row: U32, +dst: U32, e: {entry.of(lr, key, row, dst) == R.TrSame{} : R.Tr}) ->
    {flag(lr, key, row, dst) == True{} : Bool}:
  R.Lr{+hit, +ops, +next, +fresh} = lr
  same.flag(flag(R.Lr{hit, ops, next, fresh}, key, row, dst), dst, hit, ops, fresh, e)

def from.vm(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +row: U32, +dst: U32, +c: U32,
    +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool,
    e: {entry(R.vm.key(R.Vm{xs, best}), row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}) ->
    {Id.flag(R.learn(R.Vm{xs, best}, c, prog, fuel, slots, any), row, dst, xs) == True{} : Bool}:
  +vm = {R.Vm{xs, best} : R.Vm}
  +lr = R.learn(vm, c, prog, fuel, slots, any)
  +key = R.vm.key(vm)
  %Equal.sym(Bool, Id.flag(lr, row, dst, xs), flag(lr, key, row, dst), flag.key(lr, xs, best, row, dst)) : {_ == True{} : Bool}
  %Equal.sym(R.Lr, lr, Learn.from.key(key, c, prog, fuel, slots, any), Learn.learn.key(vm, c, prog, fuel, slots, any)) : {flag(_, key, row, dst) == True{} : Bool}
  same.of(Learn.from.key(key, c, prog, fuel, slots, any), key, row, dst, e)

# A live identity marker is reusable for any VM that has the row's key.
def replay.same(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +row: U32, +dst: U32,
    +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, +last: U32,
    last.eq: {last == R.seed.id() : U32}, fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    e: {entry(key, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}) ->
    {Learn.replay.lr(R.learn(R.Vm{xs, best}, c, prog, fuel, slots, any), R.Vm{xs, best}, init, pos, start, next) == R.Vm{xs, best} : R.Vm}:
  same : {entry(R.vm.key(R.Vm{xs, best}), row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr} =
    (%Equal.sym(R.Sk, R.vm.key(R.Vm{xs, best}), key, named) : {entry(_, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}; e)
  Id.learn.same(xs, best, row, dst, prog, fuel, slots, c, any, init, pos, start, next, last, last.eq,
    from.vm(xs, best, row, dst, c, prog, fuel, slots, any, same), fit)

def table(r: R.Rq) -> Array<R.Tr>:
  R.Rq{_, tab, _, _, _, _, _, _, _} = r
  tab

def store.entry(lr: R.Lr, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, -a: Array<U32>, -tab: Array<R.Tr>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +idx: U32, +row: U32, +dst: U32, +j: U32, +d: R.Dc,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {table(Id.store(lr, R.Ik{keys, n, dst}, a, tab, idx, row, j, d, R.Vm{xs, best}, init, start)) ==
      Array.set(R.Tr, tab, idx, entry.of(lr, R.vm.key(R.Vm{xs, best}), row, dst)) : Array<R.Tr>}:
  R.Lr{+hit, +ops, +k, +fresh} = lr
  +lr0 = {R.Lr{hit, ops, k, fresh} : R.Lr}
  %flag.key(lr0, xs, best, row, dst) :
    {Array.set(R.Tr, tab, idx, R.tr.of(Id.flag(lr0, row, dst, xs), dst, hit, ops, fresh)) ==
      Array.set(R.Tr, tab, idx, R.tr.of(_, dst, hit, ops, fresh)) : Array<R.Tr>}
  {==}

def context(sc: R.Sc, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>, +pos: U32,
    +c: U32, +d: U32, +start: Maybe<&2, List<&2, R.Inst>>, tags: Search.ContextTags(False{}, prog),
    live: {R.seed.skip(Fresh.items(sc), Fresh.best(sc), start, Some{Chr{d}}) == False{} : Bool}) ->
    {R.run.close(sc, prog, fuel, init, None{}, pos, Some{Chr{c}}, Some{Chr{c}}) ==
      R.run.close(sc, prog, fuel, init, start, pos, Some{Chr{c}}, Some{Chr{d}}) : R.Vm}:
  R.Sc{+xs, +m, +stop} = sc
  +sc0 = {R.Sc{xs, m, stop} : R.Sc}
  +p = {Some{Chr{c}} : Maybe<&2, Char>}
  +q = {Some{Chr{d}} : Maybe<&2, Char>}
  Equal.trans(R.Vm, R.run.close(sc0, prog, fuel, init, None{}, pos, p, p), R.run.close(sc0, prog, fuel, init, None{}, pos, p, q),
    R.run.close(sc0, prog, fuel, init, start, pos, p, q), Learn.concrete.context(sc0, prog, fuel, init, pos, c, d, None{}, {==}, tags),
    Equal.cong(Bool, R.Vm, skip => R.run.seed(skip, xs, m, prog, fuel, init, pos, p, q),
      R.seed.skip(xs, m, None{}, q), R.seed.skip(xs, m, start, q),
      Equal.trans(Bool, R.seed.skip(xs, m, None{}, q), False{}, R.seed.skip(xs, m, start, q),
        Learn.skip.safe(xs, m, None{}, q, {==}), Equal.sym(Bool, R.seed.skip(xs, m, start, q), False{}, live))))

def real.live(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +row: U32, +dst: U32,
    +c: U32, +d: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, +last.eq: {last == R.seed.id() : U32},
    +fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    e: {entry(key, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}, code: Close.Code(slots, prog),
    tags: Search.ContextTags(False{}, prog),
    live: Fresh.Active(R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best, False{}}), start, Some{Chr{d}})) ->
    {R.run.step(R.Vm{xs, best}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) == R.Vm{xs, best} : R.Vm}:
  +st = {R.Vm{xs, best} : R.Vm}
  +cx = {Some{Chr{c}} : Maybe<&2, Char>}
  +sc = R.scan(xs, prog, cx, any, R.Sc{Nil{}, best, False{}})
  %context(sc, prog, fuel, init, pos, c, d, start, tags, live) : {_ == st : R.Vm}
  %Learn.learn.no_skip(st, slots, last, last.eq, prog, fuel, c, pos, init, any, code, fit) : {_ == st : R.Vm}
  replay.same(xs, best, key, row, dst, c, prog, fuel, slots, any, init, pos, None{}, cx, last, last.eq, fit, named, e)

def replay.empty(lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +d: U32,
    fresh: {Fresh.flag(lr) == True{} : Bool}, skip: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == True{} : Bool}) ->
    {Learn.replay.lr(lr, st, init, pos, start, Some{Chr{d}}) == R.Vm{Nil{}, None{}} : R.Vm}:
  match lr:
    case R.Lr{_, +ops, _, True{}}:
      R.Vm{+xs, _} = st
      %Equal.sym(Bool, R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}), True{}, skip) :
        {R.replay.fresh(_, ops, xs, init, pos) == R.Vm{Nil{}, None{}} : R.Vm}
      {==}
    case R.Lr{+hit, +ops, +key, False{}}:
      Empty.absurd({Learn.replay.lr(R.Lr{hit, ops, key, False{}}, st, init, pos, start, Some{Chr{d}}) == R.Vm{Nil{}, None{}} : R.Vm}, B.false_ne_true()(fresh))

def real.empty(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +row: U32, +dst: U32,
    +c: U32, +d: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, +last.eq: {last == R.seed.id() : U32},
    +fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    e: {entry(key, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}, code: Close.Code(slots, prog),
    +scan: {R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best, False{}}) == Fresh.empty() : R.Sc},
    +skip: {R.seed.skip(Nil{}, None{}, start, Some{Chr{d}}) == True{} : Bool}) ->
    {R.run.step(R.Vm{xs, best}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) == R.Vm{xs, best} : R.Vm}:
  +st = {R.Vm{xs, best} : R.Vm}
  +next = {Some{Chr{d}} : Maybe<&2, Char>}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  +sc = R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best, False{}})
  %Equal.sym(R.Sc, sc, Fresh.empty(), scan) :
    {R.run.close(_, prog, fuel, init, start, pos, Some{Chr{c}}, next) == st : R.Vm}
  %Equal.sym(Bool, R.seed.skip(Nil{}, None{}, start, next), True{}, skip) :
    {R.run.seed(_, Nil{}, None{}, prog, fuel, init, pos, Some{Chr{c}}, next) == st : R.Vm}
  %replay.empty(lr, st, init, pos, start, d, Fresh.learned.empty(xs, best, slots, last, last.eq, prog, fuel, c, any, pos, init, fit, code, scan), skip) :
    {_ == st : R.Vm}
  replay.same(xs, best, key, row, dst, c, prog, fuel, slots, any, init, pos, start, next, last, last.eq, fit, named, e)

def actual.step(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +row: U32, +dst: U32,
    +c: U32, +d: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, +last.eq: {last == R.seed.id() : U32},
    +fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    e: {entry(key, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}, code: Close.Code(slots, prog), tags: Search.ContextTags(False{}, prog),
    branch: Fresh.Active(R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best, False{}}), start, Some{Chr{d}}) |
      Fresh.EmptySkip(R.scan(xs, prog, Some{Chr{c}}, any, R.Sc{Nil{}, best, False{}}), start, Some{Chr{d}})) ->
    {R.run.step(R.Vm{xs, best}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) == R.Vm{xs, best} : R.Vm}:
  match branch:
    case Inl{live}:
      real.live(xs, best, key, row, dst, c, d, prog, fuel, slots, any, init, pos, start, last, last.eq, fit, named, e, code, tags, live)
    case Inr{(empty, skip)}:
      real.empty(xs, best, key, row, dst, c, d, prog, fuel, slots, any, init, pos, start, last, last.eq, fit, named, e, code, empty, skip)

# A cached identity cell leaves the real Pike state unchanged even when
# the next scalar rejects a fresh seed.
def step.same(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +key: R.Sk, +row: U32, +dst: U32,
    +c: U32, +d: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +slots: Nat, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, last.eq: {last == R.seed.id() : U32},
    fit: N.le(Same.count(xs), U32.to_nat(last)), named: {R.vm.key(R.Vm{xs, best}) == key : R.Sk},
    e: {entry(key, row, dst, c, prog, fuel, slots, any) == R.TrSame{} : R.Tr}, code: Close.Code(slots, prog), tags: Search.ContextTags(False{}, prog)) ->
    {R.run.step(R.Vm{xs, best}, prog, fuel, init, start, any, pos, Chr{c}, Some{Chr{d}}) == R.Vm{xs, best} : R.Vm}:
  +prior = Learn.seen(best)
  +sc = {R.Sc{Nil{}, best, False{}} : R.Sc}
  +actual = R.scan(xs, prog, Some{Chr{c}}, any, sc)
  actual.step(xs, best, key, row, dst, c, d, prog, fuel, slots, any, init, pos, start, last, last.eq, fit, named, e, code, tags,
    Fresh.classify(actual, prior, start, Some{Chr{d}}, Learn.pending.scan(xs, prior, sc, prog, c, any, Fresh.pending.real(best))))
