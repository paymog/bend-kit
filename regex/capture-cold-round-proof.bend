import Base
import ./regex.bend as R
import ./capture-buffer-proof.bend as Buffer
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-cell-proof.bend as Cell
import ./capture-cache-hit-proof.bend as Hit
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-buffer-proof.bend as Cold
import ./capture-entry-proof.bend as Entry
import ./capture-fresh-proof.bend as Fresh
import ./capture-first-proof.bend as First
import ./capture-frontier-proof.bend as Frontier
import ./capture-identity-proof.bend as Identity
import ./capture-learn-proof.bend as Learn
import ./capture-origin-proof.bend as Origin
import ./capture-pruned-capacity-proof.bend as Pruned
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ./capture-warm-buffer-proof.bend as Warm
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def grows(-ar: R.Ar, st: R.Vm, +min: Nat, loaded: Warm.OfVm(ar, st, min)) -> N.le(min, Cold.capacity(ar)):
  R.Vm{+xs, +best} = st
  (+d, (+a, (+b, (+n, (same, (hd, (_, (_, (_, (_, bound)))))))))) = loaded
  %Equal.sym(R.Ar, ar, Buffer.loaded(a, b, n, U32.shln(1, d), R.Vm{xs, best}), same) : N.le(min, Cold.capacity(_))
  %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : N.le(min, _)
  bound

def source(snap: Cache.Snapshot, +src: U32) -> R.Sk:
  Cache.Snapshot{rows, _, _} = snap
  T.read(R.Sk, rows, src)

def cell(+env: Cache.Machine, +st: R.Vm, snap: Cache.Snapshot, +src: U32, +c: U32, +dst: U32,
    +named: {R.vm.key(st) == source(snap, src) : R.Sk}) ->
    {Cell.entry.of(Round.real.learn(env, st, c), R.vm.key(st), src, dst) == Capacity.written(snap, env, src, c, dst) : R.Tr}:
  Cache.Machine{+prog, +f, +slots, +any} = env
  Cache.Snapshot{+rows, +tab, +count} = snap
  +key = T.read(R.Sk, rows, src)
  +lr = R.learn(st, c, prog, f, slots, any)
  +e = {Cache.Machine{prog, f, slots, any} : Cache.Machine}
  +got = Cache.learned(e, R.vm.key(st), c)
  +want = Cache.learned(e, key, c)
  +rel = Equal.trans(R.Lr, lr, got, want, Learn.learn.key(st, c, prog, f, slots, any), Round.learned.key(e, st, key, c, named))
  %Equal.sym(R.Sk, R.vm.key(st), key, named) :
    {Cell.entry.of(lr, _, src, dst) == Capacity.written(Cache.Snapshot{rows, tab, count}, e, src, c, dst) : R.Tr}
  Equal.cong(R.Lr, R.Tr, learned => Cell.entry.of(learned, key, src, dst), lr, want, rel)

def store.vm(lr: R.Lr, ik: R.Ik, -buf: Array<U32>, -tab: Array<R.Tr>, +idx: U32, +row: U32, +j: U32, +dc: R.Dc,
    +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Entry.machine(Identity.store(lr, ik, buf, tab, idx, row, j, dc, st, init, start)) == Learn.replay.lr(lr, st, init, j, start, R.Dc.char(dc)) : R.Vm}:
  R.Lr{_, _, _, _} = lr
  R.Ik{_, _, _} = ik
  R.Vm{_, _} = st
  {==}

def learn.vm(+lr: R.Lr, -buf: Array<U32>, -tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +idx: U32, +row: U32, +j: U32, +dc: R.Dc, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) ->
    {Entry.machine(R.rq.learn(lr, buf, tab, keys, n, idx, row, j, dc, st, init, start, cap)) == Learn.replay.lr(lr, st, init, j, start, R.Dc.char(dc)) : R.Vm}:
  +ik = R.intern(keys, n, cap, Learn.key(lr))
  -rq = R.rq.learn(lr, buf, tab, keys, n, idx, row, j, dc, st, init, start, cap)
  %Equal.sym(R.Rq, rq, Identity.store(lr, ik, buf, tab, idx, row, j, dc, st, init, start),
    Round.rq.store(lr, buf, tab, keys, n, cap, idx, row, j, dc, st, init, start)) :
    {Entry.machine(_) == Learn.replay.lr(lr, st, init, j, start, R.Dc.char(dc)) : R.Vm}
  store.vm(lr, ik, buf, tab, idx, row, j, dc, st, init, start)

def ready(-ar: R.Ar, -q: R.Qst, +out: R.Vm, +min: Nat, +hist: Cache.History, +env: Cache.Machine) -> Type:
  Entry.loaded(out, ar, q, min) & Capacity.Reserves(hist, env, Cold.capacity(ar))

def attach(+env: Cache.Machine, +st: R.Vm, +snap: Cache.Snapshot, +prev: Cache.History, +src: U32, +c: U32, +dst: U32,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    -ar: R.Ar, -q: R.Qst, +min: Nat, out: R.Vm, named: {R.vm.key(st) == source(snap, src) : R.Sk},
    exact: {Learn.replay.lr(Round.real.learn(env, st, c), st, init, pos, start, next) == out : R.Vm},
    prior: Cold.Prior(Fresh.flag(Round.real.learn(env, st, c)), start, next, Origin.ops(Round.real.learn(env, st, c)), min),
    reserves: Capacity.Reserves(prev, env, min), loaded: Entry.loaded(out, ar, q, min)) ->
    ready(ar, q, out, min, Cache.Wrote{prev, snap, src, c, dst}, env):
  R.Vm{+xs, +best} = out
  (status, (+d, (+a, (+b, (+n, (+array, (+hd, (+live, (size, (os, (ss, old))))))))))) = loaded
  +lr = Round.real.learn(env, st, c)
  +p : Cache.History = Cache.Wrote{prev, snap, src, c, dst}
  +cap = L.pow2(d)
  +kept : N.le(min, cap) = old
  changed = Cold.room(lr, st, init, pos, start, next, min, cap, prior, kept,
    (%Equal.sym(R.Vm, Learn.replay.lr(lr, st, init, pos, start, next), R.Vm{xs, best}, exact) :
      N.le(Frontier.count(_), cap); live))
  newFit : Capacity.Fits(Capacity.written(snap, env, src, c, dst), cap) =
    (%cell(env, st, snap, src, c, dst, named) : Capacity.Fits(_, cap);
      Capacity.learned(lr, R.vm.key(st), src, dst, cap, changed))
  newReady : Capacity.Reserves(p, env, Cold.capacity(ar)) =
    (%Equal.sym(R.Ar, ar, Buffer.loaded(a, b, n, U32.shln(1, d), R.Vm{xs, best}), array) : Capacity.Reserves(p, env, Cold.capacity(_));
      %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), cap, Reset.cap.nat(d, hd)) : Capacity.Reserves(p, env, _);
      (Capacity.widen(prev, env, min, cap, kept, reserves), newFit))
  ((status, (d, (a, (b, (n, (array, (hd, (live, (size, (os, (ss, kept))))))))))), newReady)

def Continue(cached: Bool, -old: R.Ar, -q: R.Qst, +out: R.Vm, +init: List<&2, Maybe<&2, U32>>, +min: Nat,
    +past: Cache.History, +env: Cache.Machine) -> Type:
  match cached:
    case False{}:
      {q == R.QPlain{out} : R.Qst}
    case True{}:
      ready(R.ar.reset(out, old, init), q, out, min, past, env)

def next(cached: Bool, +env: Cache.Machine, +st: R.Vm, +snap: Cache.Snapshot, +prev: Cache.History, +src: U32, +c: U32, +dst: U32,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +next: Maybe<&2, Char>,
    -old: R.Ar, -q: R.Qst, +min: Nat, out: R.Vm, named: {R.vm.key(st) == source(snap, src) : R.Sk},
    exact: {Learn.replay.lr(Round.real.learn(env, st, c), st, init, pos, start, next) == out : R.Vm},
    prior: Cold.Prior(Fresh.flag(Round.real.learn(env, st, c)), start, next, Origin.ops(Round.real.learn(env, st, c)), min),
    reserves: Capacity.Reserves(prev, env, min), loaded: Entry.From(cached, out, old, q, init, min)) ->
    Continue(cached, old, q, out, init, min, Cache.Wrote{prev, snap, src, c, dst}, env):
  match cached:
    case False{}:
      loaded
    case True{}:
      attach(env, st, snap, prev, src, c, dst, init, pos, start, next, R.ar.reset(out, old, init), q, min, out,
        named, exact, prior, reserves, loaded)

def old.buffer(+a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +n: U32, +d: Nat, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>) -> R.Ar:
  R.Ar{T.reify(R.Th, a), T.reify(R.Th, b), n, U32.shln(1, d), best}

def packed(r: R.Rq, +env: Cache.Machine, +st: R.Vm, +snap: Cache.Snapshot, +prev: Cache.History, +src: U32, +c: U32,
    +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>, +nextChar: Maybe<&2, Char>, +cacheCap: U32,
    +a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +n: U32, +d: Nat, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    named: {R.vm.key(st) == source(snap, src) : R.Sk},
    exact: {Entry.machine(r) == Learn.replay.lr(Round.real.learn(env, st, c), st, init, pos, start, nextChar) : R.Vm},
    prior: Cold.Prior(Fresh.flag(Round.real.learn(env, st, c)), start, nextChar, Origin.ops(Round.real.learn(env, st, c)), L.pow2(d)),
    reserves: Capacity.Reserves(prev, env, L.pow2(d)), hd: N.lt(d, 32n), os: A.Shape(R.Th, d, a), ss: A.Shape(R.Th, d, b),
    +lim: Nat, +eq: {lim == L.pow2(31n) : Nat}, +fit: N.lt(Frontier.count(Entry.machine(r)), lim)) ->
    Continue(U32.is_lt(Entry.row(r), cacheCap), old.buffer(a, b, n, d, best),
      Entry.status(R.qa.from(r, old.buffer(a, b, n, d, best), init, cacheCap)),
      Entry.machine(r), init, L.pow2(d), Cache.Wrote{prev, snap, src, c, Entry.row(r)}, env):
  R.Rq{_, _, _, _, +id, _, _, R.Vm{+xs, +winner}, _} = r
  +out = {R.Vm{xs, winner} : R.Vm}
  +lr = Round.real.learn(env, st, c)
  +cached = U32.is_lt(id, cacheCap)
  -ar = old.buffer(a, b, n, d, best)
  +len = Same.count(xs)
  +count = U32.from_nat(len)
  next(cached, env, st, snap, prev, src, c, id, init, pos, start, nextChar, ar, R.qa.from.state(cached, out, ar, init), L.pow2(d),
    out, named, Equal.sym(R.Vm, out, Learn.replay.lr(lr, st, init, pos, start, nextChar), exact), prior, reserves,
    Entry.reset(cached, xs, winner, a, b, n, best, d, init, hd, os, ss, count, {==}, Reset.count.fit(len, lim, eq, fit), lim, eq, fit))

def replay.bound(lr: R.Lr, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>, +pos: U32, +start: Maybe<&2, List<&2, R.Inst>>,
    +nextChar: Maybe<&2, Char>, +f: Nat, bound: N.le(List.length(&2, R.Op, Origin.ops(lr)), f)) ->
    N.le(Frontier.count(Learn.replay.lr(lr, st, init, pos, start, nextChar)), f):
  R.Lr{hit, ops, _, fresh} = lr
  Frontier.replay(fresh, hit, ops, st, init, pos, start, nextChar, f, bound)

def learner(+env: Cache.Machine, +st: R.Vm, buf: Array<U32>, tab: Array<R.Tr>, +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32,
    +idx: U32, +j: U32, +dc: R.Dc, +c: U32, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>) -> R.Rq:
  R.rq.learn(Round.real.learn(env, st, c), buf, tab, keys, n, idx, (idx / 128 : U32), j, dc, st, init, start, cap)

def fuel(env: Cache.Machine) -> Nat:
  Cache.Machine{_, f, _, _} = env
  f

def learn.packed(env: Cache.Machine, st: R.Vm, buf: Array<U32>, tab: Array<R.Tr>, keys: R.Trie<List<&2, R.Ix>>, n: U32, cap: U32,
    idx: U32, j: U32, dc: R.Dc, c: U32, init: List<&2, Maybe<&2, U32>>, start: Maybe<&2, List<&2, R.Inst>>, ar: R.Ar) -> R.Qa:
  Cache.Machine{prog, f, slots, any} = env
  R.qa.learn.vm((ar, st), buf, tab, keys, n, idx, j, dc, c, prog, f, init, start, any, slots, cap)

# The real cold branch either hands off its replay to plain Pike, or resets
# the reusable arrays with enough room for all old writes and this new cell.
def learned(env: Cache.Machine, +st: R.Vm, +snap: Cache.Snapshot, +prev: Cache.History, buf: Array<U32>, tab: Array<R.Tr>,
    +keys: R.Trie<List<&2, R.Ix>>, +n: U32, +cap: U32, +idx: U32, +j: U32, +dc: R.Dc, +c: U32,
    +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    +a: T.Tree<R.Th>, +b: T.Tree<R.Th>, +count: U32, +d: Nat, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    named: {R.vm.key(st) == source(snap, (idx / 128 : U32)) : R.Sk},
    prior: Cold.Prior(Fresh.flag(Round.real.learn(env, st, c)), start, R.Dc.char(dc), Origin.ops(Round.real.learn(env, st, c)), L.pow2(d)),
    reserves: Capacity.Reserves(prev, env, L.pow2(d)), hd: N.lt(d, 32n), os: A.Shape(R.Th, d, a), ss: A.Shape(R.Th, d, b),
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, fuelFit: N.lt(fuel(env), lim)) ->
    Continue(U32.is_lt(Entry.row(learner(env, st, buf, tab, keys, n, cap, idx, j, dc, c, init, start)), cap), old.buffer(a, b, count, d, best),
      Entry.status(learn.packed(env, st, buf, tab, keys, n, cap, idx, j, dc, c, init, start, old.buffer(a, b, count, d, best))),
      Entry.machine(learner(env, st, buf, tab, keys, n, cap, idx, j, dc, c, init, start)), init, L.pow2(d),
      Cache.Wrote{prev, snap, (idx / 128 : U32), c, Entry.row(learner(env, st, buf, tab, keys, n, cap, idx, j, dc, c, init, start))}, env):
  Cache.Machine{+prog, +f, +slots, +any} = env
  +e = {Cache.Machine{prog, f, slots, any} : Cache.Machine}
  +lr = R.learn(st, c, prog, f, slots, any)
  +src = (idx / 128 : U32)
  +nc = R.Dc.char(dc)
  got = learner(e, st, buf, tab, keys, n, cap, idx, j, dc, c, init, start)
  +out = Learn.replay.lr(lr, st, init, j, start, nc)
  +exact = learn.vm(lr, buf, tab, keys, n, cap, idx, src, j, dc, st, init, start)
  fitOut = N.lt_of_le_of_lt(Frontier.count(out), f, lim,
    replay.bound(lr, st, init, j, start, nc, f, Frontier.learn(st, prog, f, slots, c, any)), fuelFit)
  packed(got, e, st, snap, prev, src, c, init, j, start, nc, cap, a, b, count, d, best, named, exact, prior, reserves, hd, os, ss, lim, eq,
    (%Equal.sym(R.Vm, Entry.machine(got), out, exact) : N.lt(Frontier.count(_), lim); fitOut))

def program(env: Cache.Machine) -> R.Trie<R.Inst>:
  Cache.Machine{p, _, _, _} = env
  p

def FirstRoom(start: Maybe<&2, List<&2, R.Inst>>, +env: Cache.Machine, +cap: Nat) -> Type:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      +prog = program(env)
      +f = fuel(env)
      {R.first(f, False{}, prog, R.Fs{[0], Nil{}, Nil{}}) == Some{sets} : Maybe<&2, List<&2, R.Inst>>} & N.le(First.length(sets), cap)

def reserve(start: Maybe<&2, List<&2, R.Inst>>, env: Cache.Machine, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    +c: U32, +nextChar: Maybe<&2, Char>, +cap: Nat, +last: U32, limit: {last == R.seed.id() : U32},
    fit: N.le(Same.count(xs), U32.to_nat(last)), code: Hit.Code(env), room: FirstRoom(start, env, cap)) ->
    Cold.Prior(Fresh.flag(Round.real.learn(env, R.Vm{xs, best}, c)), start, nextChar,
      Origin.ops(Round.real.learn(env, R.Vm{xs, best}, c)), cap):
  match start env:
    case None{} Cache.Machine{p, f, n, any}:
      Cold.no.start(R.learn(R.Vm{xs, best}, c, p, f, n, any), nextChar, cap)
    case Some{+sets} Cache.Machine{+p, +f, +n, +any}:
      (first, wide) = room
      Pruned.ready(xs, best, n, p, f, c, any, last, sets, nextChar, cap, limit, fit, code, wide, first)
