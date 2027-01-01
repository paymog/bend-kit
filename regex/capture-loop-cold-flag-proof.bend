import Base
import ./regex.bend as R
import ./capture-cache-table-proof.bend as Cache
import ./capture-cache-round-proof.bend as Round
import ./capture-cold-round-proof.bend as Cold
import ./capture-learn-proof.bend as Learn
import ./capture-same-proof.bend as Same
import bend-mathlib@0.8.0.0/nat.bend as N
import ./capture-entry-proof.bend as Entry
import ./capture-identity-proof.bend as Identity
import ./capture-proof.bend as Cap
import ./capture-replay-offset-proof.bend as Offset
import ./capture-round-frame-proof.bend as Frame

def same.ops(ops: List<&2, R.Op>, xs: List<&2, R.Th>, +whole: String, +i: U32) ->
    {R.ops.same(ops, Cap.threads(Cap.Utf8Offsets{whole}, xs), i) == R.ops.same(ops, xs, i) : Bool}:
  match ops xs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{R.Op{+src, +pc, +saves}, +rest} Con{R.Th{+old, caps}, +tail}:
      +k = R.op.same(saves, src, pc, i, old)
      +j = (i + 1 : U32)
      Equal.cong(Bool, Bool, flag => k && flag, R.ops.same(rest, Cap.threads(Cap.Utf8Offsets{whole}, tail), j), R.ops.same(rest, tail, j),
        same.ops(rest, tail, whole, j))

def mapped(lr: R.Lr, -row: U32, -dst: U32, +xs: List<&2, R.Th>, +whole: String) ->
    {Identity.flag(lr, row, dst, Cap.threads(Cap.Utf8Offsets{whole}, xs)) == Identity.flag(lr, row, dst, xs) : Bool}:
  R.Lr{+win, +ops, _, _} = lr
  -lead = U32.is_eq(dst, row) && U32.is_eq(win, 0)
  Equal.cong(Bool, Bool, flag => lead && flag, R.ops.same(ops, Cap.threads(Cap.Utf8Offsets{whole}, xs), 0), R.ops.same(ops, xs, 0),
    same.ops(ops, xs, whole, 0))

def stored(lr: R.Lr, ik: R.Ik, -a: Array<U32>, -tab: Array<R.Tr>, +idx: U32, +row: U32, +j: U32, +dc: R.Dc, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Frame.flag(Identity.store(lr, ik, a, tab, idx, row, j, dc, R.Vm{xs, best}, init, start)) == Identity.flag(lr, row, R.ik.id(ik), xs) : Bool}:
  R.Lr{_, _, _, _} = lr
  R.Ik{_, _, _} = ik
  {==}

def row(lr: R.Lr, ik: R.Ik, -a: Array<U32>, -tab: Array<R.Tr>, +idx: U32, +src: U32, +j: U32, +dc: R.Dc, +st: R.Vm,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Entry.row(Identity.store(lr, ik, a, tab, idx, src, j, dc, st, init, start)) == R.ik.id(ik) : U32}:
  R.Lr{_, _, _, _} = lr
  R.Ik{_, _, _} = ik
  R.Vm{_, _} = st
  {==}

def learned(lr: R.Lr, -a: Array<U32>, -tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +idx: U32, +j: U32, +dc: R.Dc, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Frame.flag(R.rq.learn(lr, a, tab, keys, n, idx, (idx / 128 : U32), j, dc, R.Vm{xs, best}, init, start, cap)) ==
      Identity.flag(lr, (idx / 128 : U32), Entry.row(R.rq.learn(lr, a, tab, keys, n, idx, (idx / 128 : U32), j, dc, R.Vm{xs, best}, init, start, cap)), xs) : Bool}:
  R.Lr{+hit, +ops, +key, +fresh} = lr
  +r = {R.Lr{hit, ops, key, fresh} : R.Lr}
  +ik = R.intern(keys, n, cap, key)
  +src = (idx / 128 : U32)
  -rq = Identity.store(r, ik, a, tab, idx, src, j, dc, R.Vm{xs, best}, init, start)
  Equal.trans(Bool, Frame.flag(rq), Identity.flag(r, src, R.ik.id(ik), xs), Identity.flag(r, src, Entry.row(rq), xs),
    stored(r, ik, a, tab, idx, src, j, dc, xs, best, init, start),
    Equal.cong(U32, Bool, id => Identity.flag(r, src, id, xs), R.ik.id(ik), Entry.row(rq),
      Equal.sym(U32, Entry.row(rq), R.ik.id(ik), row(r, ik, a, tab, idx, src, j, dc, R.Vm{xs, best}, init, start))))

def projected(env: Cache.Machine, +whole: String, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    -a: Array<U32>, -tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +idx: U32, +j: U32, +dc: R.Dc, +c: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Frame.flag(Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), a, tab, keys, n, cap, idx, j, dc, c, Cap.offsets(whole, init), start)) ==
      Identity.flag(Round.real.learn(env, R.Vm{xs, best}, c), (idx / 128 : U32),
        Entry.row(Cold.learner(env, Cap.vm.state(Cap.Utf8Offsets{whole}, R.Vm{xs, best}), a, tab, keys, n, cap, idx, j, dc, c, Cap.offsets(whole, init), start)), xs) : Bool}:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +machine = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  +st = {R.Vm{xs, best} : R.Vm}
  +ms = Cap.threads(Cap.Utf8Offsets{whole}, xs)
  +mb = Cap.best(Cap.Utf8Offsets{whole}, best)
  +vm = {R.Vm{ms, mb} : R.Vm}
  +b = Cap.offsets(whole, init)
  +src = (idx / 128 : U32)
  +lr = R.learn(vm, c, prog, fuel, slots, any)
  +scalar = R.learn(st, c, prog, fuel, slots, any)
  -rq = Cold.learner(machine, vm, a, tab, keys, n, cap, idx, j, dc, c, b, start)
  -dst = Entry.row(rq)
  -expected = Identity.flag(scalar, src, dst, xs)
  Equal.trans(Bool, Frame.flag(rq), Identity.flag(lr, src, dst, ms), expected,
    learned(lr, a, tab, keys, n, cap, idx, j, dc, ms, mb, b, start),
    Equal.trans(Bool, Identity.flag(lr, src, dst, ms), Identity.flag(lr, src, dst, xs), expected, mapped(lr, src, dst, xs, whole),
      Equal.cong(R.Lr, Bool, r => Identity.flag(r, src, dst, xs), lr, scalar, Offset.learn(whole, st, c, prog, fuel, slots, any))))

def If(same: Bool, +dst: U32, +src: U32, +out: R.Vm, +st: R.Vm) -> Type:
  match same:
    case False{}:
      Unit
    case True{}:
      {dst == src : U32} & {out == st : R.Vm}

def checked(same: Bool, env: Cache.Machine, +src: U32, +dst: U32, +xs: List<&2, R.Th>,
    +best: Maybe<&2, List<&2, Maybe<&2, U32>>>, +c: U32, +p: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +last: U32, lastEq: {last == R.seed.id() : U32},
    +fit: N.le(Same.count(xs), U32.to_nat(last)),
    flag: {same == Identity.flag(Round.real.learn(env, R.Vm{xs, best}, c), src, dst, xs) : Bool}) ->
    If(same, dst, src, Learn.replay.lr(Round.real.learn(env, R.Vm{xs, best}, c), R.Vm{xs, best}, init, p, start, R.Dc.char(dc)), R.Vm{xs, best}):
  match same env:
    case False{} Cache.Machine{_, _, _, _}:
      Unit{}
    case True{} Cache.Machine{+prog, +fuel, +slots, +any}:
      +lr = R.learn(R.Vm{xs, best}, c, prog, fuel, slots, any)
      +on = Equal.sym(Bool, True{}, Identity.flag(lr, src, dst, xs), flag)
      (Identity.id.equal(lr, src, dst, xs, on),
        Identity.learn.same(xs, best, src, dst, prog, fuel, slots, c, any, init, p, start, R.Dc.char(dc), last, lastEq, on, fit))
