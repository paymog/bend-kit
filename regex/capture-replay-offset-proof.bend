import Base
import ./regex.bend as R
import ./capture-proof.bend as Cap
import ./capture-learn-proof.bend as Learn

def pcs(+s: String, xs: List<&2, R.Th>) ->
    {R.vm.pcs(Cap.threads(Cap.Utf8Offsets{s}, xs)) == R.vm.pcs(xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Th{+pc, _}, +tail}:
      Equal.cong(List<&2, U32>, List<&2, U32>, t => pc <> t, R.vm.pcs(Cap.threads(Cap.Utf8Offsets{s}, tail)), R.vm.pcs(tail), pcs(s, tail))

def key(+s: String, st: R.Vm) -> {R.vm.key(Cap.vm.state(Cap.Utf8Offsets{s}, st)) == R.vm.key(st) : R.Sk}:
  match st:
    case R.Vm{xs, None{}}:
      Equal.cong(List<&2, U32>, R.Sk, ps => R.Sk{ps, False{}}, R.vm.pcs(Cap.threads(Cap.Utf8Offsets{s}, xs)), R.vm.pcs(xs), pcs(s, xs))
    case R.Vm{xs, Some{_}}:
      Equal.cong(List<&2, U32>, R.Sk, ps => R.Sk{ps, True{}}, R.vm.pcs(Cap.threads(Cap.Utf8Offsets{s}, xs)), R.vm.pcs(xs), pcs(s, xs))

def learn(+s: String, +st: R.Vm, +c: U32, +prog: R.Trie<R.Inst>, +f: Nat, +slots: Nat, +any: Bool) ->
    {R.learn(Cap.vm.state(Cap.Utf8Offsets{s}, st), c, prog, f, slots, any) == R.learn(st, c, prog, f, slots, any) : R.Lr}:
  +mapped = Cap.vm.state(Cap.Utf8Offsets{s}, st)
  +k = R.vm.key(st)
  +m = R.vm.key(mapped)
  +raw = R.learn(st, c, prog, f, slots, any)
  +from = Learn.from.key(k, c, prog, f, slots, any)
  Equal.trans(R.Lr, R.learn(mapped, c, prog, f, slots, any), Learn.from.key(m, c, prog, f, slots, any), raw,
    Learn.learn.key(mapped, c, prog, f, slots, any), Equal.trans(R.Lr, Learn.from.key(m, c, prog, f, slots, any), from, raw,
      Equal.cong(R.Sk, R.Lr, row => Learn.from.key(row, c, prog, f, slots, any), m, k, key(s, st)),
      Equal.sym(R.Lr, raw, from, Learn.learn.key(st, c, prog, f, slots, any))))

def at(+s: String, xs: List<&2, R.Th>, +n: Nat, +init: List<&2, Maybe<&2, U32>>) ->
    {Cap.offsets(s, R.caps.at(List.get(&2, R.Th, xs, n), init)) ==
      R.caps.at(List.get(&2, R.Th, Cap.threads(Cap.Utf8Offsets{s}, xs), n), Cap.offsets(s, init)) : List<&2, Maybe<&2, U32>>}:
  match xs n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{R.Th{_, _}, _} 0n:
      {==}
    case Con{_, t} 1n+k:
      at(s, t, k, init)

def source(seed: Bool, +s: String, +src: U32, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>) ->
    {Cap.offsets(s, R.caps.of.if(seed, src, xs, init)) ==
      R.caps.of.if(seed, src, Cap.threads(Cap.Utf8Offsets{s}, xs), Cap.offsets(s, init)) : List<&2, Maybe<&2, U32>>}:
  match seed:
    case True{}:
      {==}
    case False{}:
      at(s, xs, U32.to_nat(src), init)

def saves(+s: String, ks: List<&2, U32>, +caps: List<&2, Maybe<&2, U32>>, +p: U32) ->
    {Cap.offsets(s, R.saves.put(ks, caps, p)) == R.saves.put(ks, Cap.offsets(s, caps), Cap.offset(s, p)) : List<&2, Maybe<&2, U32>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +tail}:
      +j = U32.to_nat(k)
      %Cap.set.offsets(s, caps, j, p) : {Cap.offsets(s, R.saves.put(tail, List.set(&2, Maybe<&2, U32>, caps, j, Some{p}), p)) ==
        R.saves.put(tail, _, Cap.offset(s, p)) : List<&2, Maybe<&2, U32>>}
      saves(s, tail, List.set(&2, Maybe<&2, U32>, caps, j, Some{p}), p)

def replay(+s: String, ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +p: U32) ->
    {Cap.threads(Cap.Utf8Offsets{s}, R.replay(ops, xs, init, p)) ==
      R.replay(ops, Cap.threads(Cap.Utf8Offsets{s}, xs), Cap.offsets(s, init), Cap.offset(s, p)) : List<&2, R.Th>}:
  match ops:
    case Nil{}:
      {==}
    case Con{R.Op{+src, +pc, +ks}, +tail}:
      +pr = {Cap.Utf8Offsets{s} : Cap.Projection}
      +map = Cap.threads(pr, xs)
      +caps = R.caps.of(src, xs, init)
      +init2 = Cap.offsets(s, init)
      +q = Cap.offset(s, p)
      %Equal.sym(List<&2, Maybe<&2, U32>>, Cap.offsets(s, R.saves.put(ks, caps, p)), R.saves.put(ks, Cap.offsets(s, caps), q), saves(s, ks, caps, p)) :
        {R.Th{pc, _} <> Cap.threads(pr, R.replay(tail, xs, init, p)) ==
          R.Th{pc, R.saves.put(ks, R.caps.of(src, map, init2), q)} <> R.replay(tail, map, init2, q) : List<&2, R.Th>}
      %source(U32.is_eq(src, R.seed.id()), s, src, xs, init) : {R.Th{pc, R.saves.put(ks, Cap.offsets(s, caps), q)} <> Cap.threads(pr, R.replay(tail, xs, init, p)) ==
        R.Th{pc, R.saves.put(ks, _, q)} <> R.replay(tail, map, init2, q) : List<&2, R.Th>}
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, rest => R.Th{pc, R.saves.put(ks, Cap.offsets(s, caps), q)} <> rest,
        Cap.threads(pr, R.replay(tail, xs, init, p)), R.replay(tail, map, init2, q), replay(s, tail, xs, init, p))

def best(none: Bool, +s: String, +hit: U32, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +m: Maybe<&2, List<&2, Maybe<&2, U32>>>) ->
    {Cap.best(Cap.Utf8Offsets{s}, R.replay.best(none, hit, xs, init, m)) ==
      R.replay.best(none, hit, Cap.threads(Cap.Utf8Offsets{s}, xs), Cap.offsets(s, init), Cap.best(Cap.Utf8Offsets{s}, m)) : Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  match none:
    case True{}:
      {==}
    case False{}:
      +src = (hit - 1 : U32)
      +m2 = Cap.threads(Cap.Utf8Offsets{s}, xs)
      Equal.cong(List<&2, Maybe<&2, U32>>, Maybe<&2, List<&2, Maybe<&2, U32>>>, cs => Some{cs},
        Cap.offsets(s, R.caps.of(src, xs, init)), R.caps.of(src, m2, Cap.offsets(s, init)), source(U32.is_eq(src, R.seed.id()), s, src, xs, init))

def fresh(skip: Bool, +s: String, +ops: List<&2, R.Op>, +xs: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +p: U32) ->
    {Cap.vm.state(Cap.Utf8Offsets{s}, R.replay.fresh(skip, ops, xs, init, p)) ==
      R.replay.fresh(skip, ops, Cap.threads(Cap.Utf8Offsets{s}, xs), Cap.offsets(s, init), Cap.offset(s, p)) : R.Vm}:
  match skip:
    case True{}:
      {==}
    case False{}:
      +pr = {Cap.Utf8Offsets{s} : Cap.Projection}
      Equal.cong(List<&2, R.Th>, R.Vm, ths => R.Vm{ths, None{}}, Cap.threads(pr, R.replay(ops, xs, init, p)),
        R.replay(ops, Cap.threads(pr, xs), Cap.offsets(s, init), Cap.offset(s, p)), replay(s, ops, xs, init, p))

def apply(flag: Bool, +s: String, +hit: U32, +ops: List<&2, R.Op>, st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) ->
    {Cap.vm.state(Cap.Utf8Offsets{s}, R.replay.vm(flag, hit, ops, st, init, p, start, next)) ==
      R.replay.vm(flag, hit, ops, Cap.vm.state(Cap.Utf8Offsets{s}, st), Cap.offsets(s, init), Cap.offset(s, p), start, next) : R.Vm}:
  match flag st:
    case True{} R.Vm{xs, _}:
      fresh(R.seed.skip(Nil{}, None{}, start, next), s, ops, xs, init, p)
    case False{} R.Vm{+xs, +m}:
      +pr = {Cap.Utf8Offsets{s} : Cap.Projection}
      +ths = Cap.threads(pr, xs)
      +ms = Cap.best(pr, m)
      +init2 = Cap.offsets(s, init)
      +q = Cap.offset(s, p)
      +none = U32.is_eq(hit, 0)
      %replay(s, ops, xs, init, p) :
        {R.Vm{Cap.threads(pr, R.replay(ops, xs, init, p)), Cap.best(pr, R.replay.best(none, hit, xs, init, m))} ==
          R.Vm{_, R.replay.best(none, hit, ths, init2, ms)} : R.Vm}
      Equal.cong(Maybe<&2, List<&2, Maybe<&2, U32>>>, R.Vm, b => R.Vm{Cap.threads(pr, R.replay(ops, xs, init, p)), b},
        Cap.best(pr, R.replay.best(none, hit, xs, init, m)), R.replay.best(none, hit, ths, init2, ms), best(none, s, hit, xs, init, m))

def learned(lr: R.Lr, +s: String, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +p: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>) ->
    {Cap.vm.state(Cap.Utf8Offsets{s}, Learn.replay.lr(lr, st, init, p, start, next)) ==
      Learn.replay.lr(lr, Cap.vm.state(Cap.Utf8Offsets{s}, st), Cap.offsets(s, init), Cap.offset(s, p), start, next) : R.Vm}:
  R.Lr{hit, ops, _, flag} = lr
  apply(flag, s, hit, ops, st, init, p, start, next)

def round(+s: String, +st: R.Vm, +slots: Nat, +prog: R.Trie<R.Inst>, +fuel: Nat, +c: U32, +any: Bool, +init: List<&2, Maybe<&2, U32>>,
    +p: U32, +j: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>, pos: {j == Cap.offset(s, p) : U32}) ->
    {Learn.replay.lr(R.learn(Cap.vm.state(Cap.Utf8Offsets{s}, st), c, prog, fuel, slots, any), Cap.vm.state(Cap.Utf8Offsets{s}, st),
      Cap.offsets(s, init), j, start, next) ==
      Cap.vm.state(Cap.Utf8Offsets{s}, Learn.replay.lr(R.learn(st, c, prog, fuel, slots, any), st, init, p, start, next)) : R.Vm}:
  +pr = {Cap.Utf8Offsets{s} : Cap.Projection}
  +mapped = Cap.vm.state(pr, st)
  +lr = R.learn(st, c, prog, fuel, slots, any)
  +out = Cap.vm.state(pr, Learn.replay.lr(lr, st, init, p, start, next))
  %Equal.sym(U32, j, Cap.offset(s, p), pos) :
    {Learn.replay.lr(R.learn(mapped, c, prog, fuel, slots, any), mapped, Cap.offsets(s, init), _, start, next) == out : R.Vm}
  %Equal.sym(R.Lr, R.learn(mapped, c, prog, fuel, slots, any), lr, learn(s, st, c, prog, fuel, slots, any)) :
    {Learn.replay.lr(_, mapped, Cap.offsets(s, init), Cap.offset(s, p), start, next) == out : R.Vm}
  Equal.sym(R.Vm, out, Learn.replay.lr(lr, mapped, Cap.offsets(s, init), Cap.offset(s, p), start, next), learned(lr, s, st, init, p, start, next))
