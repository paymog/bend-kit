import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-buffer-proof.bend as Buffer
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-table-proof.bend as Cache
import ./capture-cache-round-proof.bend as Round
import ./capture-close-proof.bend as Close
import ./capture-learn-proof.bend as Capture
import ./capture-same-proof.bend as Same
import ./capture-spin-proof.bend as Spin
import ./dfa-array-proof.bend as A
import ./dfa-column-proof.bend as Col
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def normal(lr: R.Lr, dst: U32) -> R.Tr:
  R.Lr{hit, ops, _, fresh} = lr
  R.Tr{dst, hit, ops, fresh}

def stored.normal(same: Bool, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, +dst: U32,
    +j: U32, +win: U32, +outs: List<&2, R.Op>, +seed: Bool,
    exact: {R.tr.of(same, dst, hit, ops, fresh) == R.Tr{j, win, outs, seed} : R.Tr}) ->
    {R.Tr{dst, hit, ops, fresh} == R.Tr{j, win, outs, seed} : R.Tr}:
  match same:
    case False{}:
      exact
    case True{}:
      Empty.absurd({R.Tr{dst, hit, ops, fresh} == R.Tr{j, win, outs, seed} : R.Tr}, (%exact : Spin.IsSame(_); Unit{}))

def cell.normal(lr: R.Lr, +sk: R.Sk, +row: U32, +dst: U32, +j: U32, +win: U32, +outs: List<&2, R.Op>, +seed: Bool,
    exact: {Cell.entry.of(lr, sk, row, dst) == R.Tr{j, win, outs, seed} : R.Tr}) ->
    {normal(lr, dst) == R.Tr{j, win, outs, seed} : R.Tr}:
  R.Lr{+hit, +ops, +k, +fresh} = lr
  stored.normal(Cell.flag(R.Lr{hit, ops, k, fresh}, sk, row, dst), hit, ops, fresh, dst, j, win, outs, seed, exact)

def real.normal(env: Cache.Machine, +st: R.Vm, +sk: R.Sk, +row: U32, +c: U32, +dst: U32,
    +j: U32, +win: U32, +outs: List<&2, R.Op>, +seed: Bool, named: {R.vm.key(st) == sk : R.Sk},
    exact: {Cache.value(env, sk, row, c, dst) == R.Tr{j, win, outs, seed} : R.Tr}) ->
    {normal(Round.real.learn(env, st, c), dst) == R.Tr{j, win, outs, seed} : R.Tr}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  %Equal.sym(R.Lr, lr, Capture.from.key(R.vm.key(st), c, prog, fuel, slots, any), Capture.learn.key(st, c, prog, fuel, slots, any)) :
    {normal(_, dst) == R.Tr{j, win, outs, seed} : R.Tr}
  %Equal.sym(R.Lr, Cache.learned(e, R.vm.key(st), c), Cache.learned(e, sk, c), Round.learned.key(e, st, sk, c, named)) :
    {normal(_, dst) == R.Tr{j, win, outs, seed} : R.Tr}
  cell.normal(Capture.from.key(sk, c, prog, fuel, slots, any), sk, row, dst, j, win, outs, seed, exact)

def normal.step(lr: R.Lr, a: Array<U32>, tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +idx: U32,
    +j: U32, +dc: R.Dc, ar: R.Ar, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +slots: Nat, +cap: U32, +dst: U32) -> R.Qa:
  R.qa.cached((tab, normal(lr, dst)), a, keys, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap)

def now(lr: R.Lr, -a: Array<U32>, -tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +idx: U32,
    +j: U32, +dc: R.Dc, -ar: R.Ar, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +any: Bool, +slots: Nat, +cap: U32, +dst: U32) ->
    {normal.step(lr, a, tab, keys, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap, dst) ==
      R.Qa{a, tab, keys, n, dst, j, dc, R.qa.status(Buffer.cached.run(lr, ar, init, j, start, R.Dc.char(dc))), False{}} : R.Qa}:
  R.Lr{_, _, _, _} = lr
  {==}

def output(lr: R.Lr, a: Array<U32>, tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +j: U32, +dc: R.Dc, +dst: U32,
    +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +cap: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> R.Qa:
  R.Qa{a, tab, keys, n, dst, j, dc, R.qa.status(Buffer.cached.result(lr, Ar.filled(xs, base, 0), spare, xs, cap, best, init, j, start, R.Dc.char(dc))), False{}}

def Code(env: Cache.Machine) -> Data:
  Cache.Machine{prog, _, slots, _} = env
  Close.Code(slots, prog)

def use(env: Cache.Machine, cell: Array<R.Tr> & R.Tr, a: Array<U32>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +row: U32, +c: U32, +j: U32, +dc: R.Dc, ar: R.Ar, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32) -> R.Qa:
  Cache.Machine{prog, fuel, slots, any} = env
  R.qa.cached(cell, a, ix, n, Col.offset(row, c), j, dc, ar, c, prog, fuel, init, start, any, slots, cap)

def warm(+xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +cache: Cache.Machine, +sk: R.Sk, +row: U32, +c: U32,
    +dst: U32, +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, -a: Array<U32>, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>,
    +n: U32, +j: U32, +dc: R.Dc, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +count: U32, +cap: U32, +d: Nat,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, size: {U32.to_nat(count) == Same.count(xs) : Nat},
    hd: N.lt(d, 32n), into: N.lt(L.pow2(d), L.pow2(32n)), shape: A.Shape(R.Th, d, base), room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)),
    code: Code(cache), named: {R.vm.key(R.Vm{xs, best}) == sk : R.Sk},
    exact: {Cache.value(cache, sk, row, c, dst) == R.Tr{actual, hit, ops, fresh} : R.Tr}) ->
    {use(cache, (tab, R.Tr{actual, hit, ops, fresh}), a, ix, n, row, c, j, dc, Buffer.loaded(base, spare, count, cap, R.Vm{xs, best}), init, start, cap) ==
      output(Round.real.learn(cache, R.Vm{xs, best}, c), a, tab, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start) : R.Qa}:
  Cache.Machine{+prog, +fuel, +slots, +any} = cache
  +cache0 = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +st = {R.Vm{xs, best} : R.Vm}
  +lr = R.learn(st, c, prog, fuel, slots, any)
  -ar = Buffer.loaded(base, spare, count, cap, st)
  +idx = Col.offset(row, c)
  -want = output(lr, a, tab, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start)
  %real.normal(cache0, st, sk, row, c, dst, actual, hit, ops, fresh, named, exact) :
    {R.qa.cached((tab, _), a, ix, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap) == want : R.Qa}
  %Equal.sym(R.Qa, normal.step(lr, a, tab, ix, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap, dst),
    R.Qa{a, tab, ix, n, dst, j, dc, R.qa.status(Buffer.cached.run(lr, ar, init, j, start, R.Dc.char(dc))), False{}},
    now(lr, a, tab, ix, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap, dst)) : {_ == want : R.Qa}
  %Equal.sym(R.Ar, Buffer.cached.run(lr, ar, init, j, start, R.Dc.char(dc)),
    Buffer.cached.result(lr, Ar.filled(xs, base, 0), spare, xs, cap, best, init, j, start, R.Dc.char(dc)),
    Buffer.cached.learn(xs, best, slots, base, spare, count, cap, prog, fuel, c, any, d, init, j, start, R.Dc.char(dc), size, hd, into, shape, room, code)) :
    {R.Qa{a, tab, ix, n, dst, j, dc, R.qa.status(_), False{}} == want : R.Qa}
  {==}

def Warm(+rows: T.Tree<R.Sk>, +n: U32, +cache: Cache.Machine, +row: U32, +c: U32, -got: R.Qa, -a: Array<U32>, -tab: Array<R.Tr>,
    +ix: R.Trie<List<&2, R.Ix>>, +j: U32, +dc: R.Dc, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +cap: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> Type:
  &dst:U32 -> {got == output(Round.real.learn(cache, R.Vm{xs, best}, c), a, tab, ix, n, j, dc, dst, base, spare, xs, best, cap, init, start) : R.Qa} &
    Cache.Target(rows, n, cache, T.read(R.Sk, rows, row), c, dst)

def warm.read(+rows: T.Tree<R.Sk>, +tab: T.Tree<R.Tr>, +n: U32, +cache: Cache.Machine, +row: U32, +c: U32,
    +actual: U32, +hit: U32, +ops: List<&2, R.Op>, +fresh: Bool, -a: Array<U32>, +ix: R.Trie<List<&2, R.Ix>>,
    +j: U32, +dc: R.Dc, +base: T.Tree<R.Th>, +spare: T.Tree<R.Th>, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +count: U32, +cap: U32, +d: Nat, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    size: {U32.to_nat(count) == Same.count(xs) : Nat}, hd: N.lt(d, 32n), into: N.lt(L.pow2(d), L.pow2(32n)), shape: A.Shape(R.Th, d, base),
    room: N.le(Nat.add(0n, Same.count(xs)), L.pow2(d)), code: Code(cache), named: {R.vm.key(R.Vm{xs, best}) == T.read(R.Sk, rows, row) : R.Sk},
    read: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.Tr{actual, hit, ops, fresh}) : Array<R.Tr> & R.Tr},
    known: Cache.Entry(R.Tr{actual, hit, ops, fresh}, rows, n, cache, row, c)) ->
    Warm(rows, n, cache, row, c, use(cache, Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)), a, ix, n, row, c, j, dc,
      Buffer.loaded(base, spare, count, cap, R.Vm{xs, best}), init, start, cap), a, T.reify(R.Tr, tab), ix, j, dc, base, spare, xs, best, cap, init, start):
  (_, (+dst, (exact, target))) = known
  +tr = {R.Tr{actual, hit, ops, fresh} : R.Tr}
  -t = T.reify(R.Tr, tab)
  -ar = Buffer.loaded(base, spare, count, cap, R.Vm{xs, best})
  %Equal.sym(Array<R.Tr> & R.Tr, Array.get(R.Tr, t, Col.offset(row, c)), (t, tr), read) :
    Warm(rows, n, cache, row, c, use(cache, _, a, ix, n, row, c, j, dc, ar, init, start, cap), a, t, ix, j, dc, base, spare, xs, best, cap, init, start)
  (dst, (warm(xs, best, cache, T.read(R.Sk, rows, row), row, c, dst, actual, hit, ops, fresh, a, t, ix, n, j, dc, base, spare, count, cap, d,
    init, start, size, hd, into, shape, room, code, named, exact), target))

def row.floor(+idx: U32, +row: U32, +c: U32, fit: N.lt(U32.to_nat(c), 128n),
    addr: {U32.to_nat(idx) == Col.flat(128n, U32.to_nat(row), U32.to_nat(c)) : Nat}) -> {(idx / 128 : U32) == row : U32}:
  +q = (idx / 128 : U32)
  L.u32_to_nat_inj(q, row,
    Equal.trans(Nat, U32.to_nat(q), Nat.div(U32.to_nat(idx), 128n), U32.to_nat(row), L.u32_div_nat(idx, 128, {==}),
      (%Equal.sym(Nat, U32.to_nat(idx), Col.flat(128n, U32.to_nat(row), U32.to_nat(c)), addr) : {Nat.div(_, 128n) == U32.to_nat(row) : Nat};
        Col.flat.row(U32.to_nat(row), U32.to_nat(c), 127n, fit))))

def row(+row: U32, +c: U32, +d: Nat, limit: N.lt(Nat.add(d, 7n), 32n), fit: N.lt(U32.to_nat(row), L.pow2(d)), +ascii: N.lt(U32.to_nat(c), 128n)) ->
    {(Col.offset(row, c) / 128 : U32) == row : U32}:
  row.floor(Col.offset(row, c), row, c, ascii, Col.offset.exact(row, c, 128, Col.nat.fit(row, c, d, limit, fit, ascii)))

def same.case(cache: Cache.Machine, -a: Array<U32>, +tab: T.Tree<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32,
    +row: U32, +c: U32, +j: U32, +dc: R.Dc, -ar: R.Ar, +cap: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {use(cache, (T.reify(R.Tr, tab), R.TrSame{}), a, ix, n, row, c, j, dc, ar, init, start, cap) ==
      R.Qa{a, T.reify(R.Tr, tab), ix, n, (Col.offset(row, c) / 128 : U32), j, dc, R.qa.status(ar), True{}} : R.Qa}:
  Cache.Machine{_, _, _, _} = cache
  {==}

def same.read(+cache: Cache.Machine, +tab: T.Tree<R.Tr>, +n: U32, +ix: R.Trie<List<&2, R.Ix>>, +row: U32, +c: U32,
    -a: Array<U32>, +j: U32, +dc: R.Dc, -ar: R.Ar, +cap: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    rd: {Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)) == (T.reify(R.Tr, tab), R.TrSame{}) : Array<R.Tr> & R.Tr},
    id: {(Col.offset(row, c) / 128 : U32) == row : U32}) ->
    {use(cache, Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)), a, ix, n, row, c, j, dc, ar, init, start, cap) ==
      R.Qa{a, T.reify(R.Tr, tab), ix, n, row, j, dc, R.qa.status(ar), True{}} : R.Qa}:
  %Equal.sym(Array<R.Tr> & R.Tr, Array.get(R.Tr, T.reify(R.Tr, tab), Col.offset(row, c)), (T.reify(R.Tr, tab), R.TrSame{}), rd) :
    {use(cache, _, a, ix, n, row, c, j, dc, ar, init, start, cap) == R.Qa{a, T.reify(R.Tr, tab), ix, n, row, j, dc, R.qa.status(ar), True{}} : R.Qa}
  %id : {use(cache, (T.reify(R.Tr, tab), R.TrSame{}), a, ix, n, row, c, j, dc, ar, init, start, cap) ==
    R.Qa{a, T.reify(R.Tr, tab), ix, n, _, j, dc, R.qa.status(ar), True{}} : R.Qa}
  same.case(cache, a, tab, ix, n, row, c, j, dc, ar, cap, init, start)
