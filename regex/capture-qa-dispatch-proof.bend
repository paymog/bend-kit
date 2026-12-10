import Base
import ./regex.bend as R
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-intern-proof.bend as Intern
import ./dfa-column-proof.bend as Col

def step(env: Cache.Machine, input: Array<U32> & R.Dc, +j: U32, tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    ar: R.Ar, +c: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32) -> R.Qa:
  Cache.Machine{prog, fuel, slots, any} = env
  R.qa.step(input, j, tab, ix, n, row, ar, c, prog, fuel, init, start, any, slots, cap)

def test(+c: U32, +row: U32, +cap: U32, +dc: R.Dc) -> Bool:
  U32.is_lt(c, 128) && U32.is_lt(row, cap) && Maybe.is_some(&2, Char, R.Dc.char(dc))

def cached(env: Cache.Machine, -a: Array<U32>, +j: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    -ar: R.Ar, +c: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32,
    on: {test(c, row, cap, dc) == True{} : Bool}) ->
    {step(env, (a, dc), j, tab, ix, n, row, ar, c, init, start, cap) ==
      Hit.use(env, Array.get(R.Tr, tab, Col.offset(row, c)), a, ix, n, row, c, j, dc, ar, init, start, cap) : R.Qa}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  %Equal.sym(Bool, test(c, row, cap, dc), True{}, on) :
    {R.qa.pick(_, a, tab, ix, n, row, j, dc, ar, c, prog, fuel, init, start, any, slots, cap) ==
      Hit.use(Cache.Machine{prog, fuel, slots, any}, Array.get(R.Tr, tab, Col.offset(row, c)), a, ix, n, row, c, j, dc, ar, init, start, cap) : R.Qa}
  {==}

def miss(env: Cache.Machine, -a: Array<U32>, +j: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    -ar: R.Ar, +st: R.Vm, +c: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32,
    read: {Array.get(R.Tr, tab, Col.offset(row, c)) == (tab, R.TrNo{}) : Array<R.Tr> & R.Tr},
    vm: {R.ar.vm(ar) == (ar, st) : R.Ar & R.Vm}) ->
    {Hit.use(env, Array.get(R.Tr, tab, Col.offset(row, c)), a, ix, n, row, c, j, dc, ar, init, start, cap) ==
      Cold.learn.packed(env, st, a, tab, ix, n, cap, Col.offset(row, c), j, dc, c, init, start, ar) : R.Qa}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +idx = Col.offset(row, c)
  %Equal.sym(Array<R.Tr> & R.Tr, Array.get(R.Tr, tab, idx), (tab, R.TrNo{}), read) :
    {R.qa.cached(_, a, ix, n, idx, j, dc, ar, c, prog, fuel, init, start, any, slots, cap) ==
      R.qa.learn.vm((ar, st), a, tab, ix, n, idx, j, dc, c, prog, fuel, init, start, any, slots, cap) : R.Qa}
  Equal.cong(R.Ar & R.Vm, R.Qa, pair => R.qa.learn.vm(pair, a, tab, ix, n, idx, j, dc, c, prog, fuel, init, start, any, slots, cap), R.ar.vm(ar), (ar, st), vm)

def plain(env: Cache.Machine, -a: Array<U32>, +j: U32, -tab: Array<R.Tr>, +ix: R.Trie<List<&2, R.Ix>>, +n: U32, +row: U32,
    -ar: R.Ar, +st: R.Vm, +c: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>, +cap: U32,
    off: {test(c, row, cap, dc) == False{} : Bool}, vm: {R.ar.vm(ar) == (ar, st) : R.Ar & R.Vm}) ->
    {step(env, (a, dc), j, tab, ix, n, row, ar, c, init, start, cap) ==
      Intern.packed(env, st, ar, a, tab, ix, n, cap, j, dc, c, init, start) : R.Qa}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  %Equal.sym(Bool, test(c, row, cap, dc), False{}, off) :
    {R.qa.pick(_, a, tab, ix, n, row, j, dc, ar, c, prog, fuel, init, start, any, slots, cap) ==
      R.qa.real.vm((ar, st), (a, dc), j, tab, ix, n, c, prog, fuel, init, start, any, cap) : R.Qa}
  Equal.cong(R.Ar & R.Vm, R.Qa, pair => R.qa.real.vm(pair, (a, dc), j, tab, ix, n, c, prog, fuel, init, start, any, cap), R.ar.vm(ar), (ar, st), vm)
