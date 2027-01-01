import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as C
import ../lemmas/array.bend as T
import ../bits/array-proof.bend as Index
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def table.set(write: Bool, +t: T.Tree<U32>, +i: U32, +v: U32) -> T.Tree<U32>:
  match write:
    case True{}:
      A.put(U32, t, i, v)
    case False{}:
      t

def table.set.bridge(write: Bool, +t: T.Tree<U32>, +i: U32, +v: U32) ->
    {T.reify(U32, table.set(write, t, i, v)) == R.dfa.store(write, T.reify(U32, t), i, v) : Array<U32>}:
  match write:
    case True{}:
      A.put.bridge(U32, t, i, v)
    case False{}:
      {==}

def table.set.shape(write: Bool, +d: Nat, +t: T.Tree<U32>, +i: U32, +v: U32, h: A.Shape(U32, d, t)) ->
    A.Shape(U32, d, table.set(write, t, i, v)):
  match write:
    case True{}:
      A.put.shape(U32, d, t, i, v, h)
    case False{}:
      h

def table.set.other(write: Bool, +d: Nat, +t: T.Tree<U32>, +i: U32, +j: U32, +v: U32,
    shape: A.Shape(U32, d, t), dep: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    ne: {U32.is_eq(i, j) == False{} : Bool}) ->
    {T.read(U32, table.set(write, t, i, v), j) == T.read(U32, t, j) : U32}:
  match write:
    case True{}:
      A.put.other(U32, d, t, i, j, v, shape, dep, hi, hj, ne)
    case False{}:
      {==}

def table.set.same(write: Bool, +t: T.Tree<U32>, +i: U32, +v: U32) ->
    {T.read(U32, table.set(write, t, i, v), i) == Bool.pick(U32, write, v, T.read(U32, t, i)) : U32}:
  match write:
    case True{}:
      A.put.same(U32, t, i, v)
    case False{}:
      {==}

def LiveCell(live: Bool, +a: T.Tree<R.Sk>, +n: Nat, +k: R.Sk, +id: U32) -> Data:
  match live:
    case True{}:
      C.Cell(a, n, k, id)
    case False{}:
      Unit

def live.cell(live: Bool, +a: T.Tree<R.Sk>, +n: Nat, +k: R.Sk, +id: U32, cell: C.Cell(a, n, k, id)) -> LiveCell(live, a, n, k, id):
  match live:
    case True{}:
      cell
    case False{}:
      Unit{}

def StateChange(+a: T.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk, +ik: R.Ik) -> Type:
  &b: T.Tree<R.Sk> ->
  {T.reify(R.Sk, b) == C.states(ik, T.reify(R.Sk, a), k) : Array<R.Sk>} &
  A.Shape(R.Sk, d, b) &
  C.Keys(b, U32.to_nat(R.ik.n(ik)), R.ik.keys(ik)) &
  LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)), k, R.ik.id(ik)) &
  C.ReadFrame(a, b, n)

def change.live(+a: T.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk, +ik: R.Ik, change: C.Interned(a, d, n, k, ik)) ->
    StateChange(a, d, n, k, ik):
  (+b, eq, shape, keys, cell, frame) = change
  +id = R.ik.id(ik)
  (b, eq, shape, keys, live.cell(U32.is_ne(id, R.seed.id()), b, U32.to_nat(R.ik.n(ik)), k, id, cell), frame)

def change.none(+a: T.Tree<R.Sk>, +d: Nat, +n: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: A.Shape(R.Sk, d, a), ok: C.Keys(a, U32.to_nat(n), keys)) -> StateChange(a, d, n, k, R.Ik{keys, n, R.seed.id()}):
  (a, {==}, shape, ok, Unit{}, (C.Keep{}, {==}))

def change.room(room: Bool, +a: T.Tree<R.Sk>, +d: Nat, +n: U32, +cap: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: A.Shape(R.Sk, d, a), dep: N.lt(d, 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    test: {U32.is_lt(n, cap) == room : Bool}, old: C.Keys(a, U32.to_nat(n), keys)) ->
    StateChange(a, d, n, k, R.intern.full(room, keys, n, k)):
  match room:
    case True{}:
      change.live(a, d, n, k, R.intern.full(True{}, keys, n, k),
        C.intern.in.room(a, d, n, keys, k, shape, dep,
          N.lt_of_lt_of_le(U32.to_nat(n), U32.to_nat(cap), L.pow2(d), Index.u32_lt_bound(n, cap, test), cap.fit), old))
    case False{}:
      change.none(a, d, n, keys, k, shape, old)

def change(+hit: Bool, +a: T.Tree<R.Sk>, +d: Nat, +n: U32, +cap: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: A.Shape(R.Sk, d, a), dep: N.lt(d, 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    old: C.Keys(a, U32.to_nat(n), keys)) -> StateChange(a, d, n, k, R.dfa.ik(hit, keys, n, cap, k)):
  match hit:
    case True{}:
      change.none(a, d, n, keys, k, shape, old)
    case False{}:
      change.room(U32.is_lt(n, cap), a, d, n, cap, keys, k, shape, dep, cap.fit, {==}, old)

def observed(+ik: R.Ik, +hit: Bool, +idx: U32, +ascii: Bool, +tab: T.Tree<U32>, +sts: T.Tree<R.Sk>) -> R.Dl:
  +j = R.ik.id(ik)
  R.Dl{T.reify(U32, table.set(ascii, tab, idx, R.dfa.entry(hit, j))), T.reify(R.Sk, sts), R.ik.keys(ik), R.ik.n(ik), j, hit}

def change.record(+ik: R.Ik, +hit: Bool, +idx: U32, +ascii: Bool, +e: U32, +tab: T.Tree<U32>, +a: T.Tree<R.Sk>, +b: T.Tree<R.Sk>,
    +k: R.Sk, eq: {T.reify(R.Sk, b) == C.states(ik, T.reify(R.Sk, a), k) : Array<R.Sk>}) ->
    {R.Dl{T.reify(U32, table.set(ascii, tab, idx, e)), T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit} ==
      R.Dl{R.dfa.store(ascii, T.reify(U32, tab), idx, e), C.states(ik, T.reify(R.Sk, a), k), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit} : R.Dl}:
  Equal.trans(R.Dl,
    R.Dl{T.reify(U32, table.set(ascii, tab, idx, e)), T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit},
    R.Dl{R.dfa.store(ascii, T.reify(U32, tab), idx, e), T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit},
    R.Dl{R.dfa.store(ascii, T.reify(U32, tab), idx, e), C.states(ik, T.reify(R.Sk, a), k), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit},
    Equal.cong(Array<U32>, R.Dl, t => R.Dl{t, T.reify(R.Sk, b), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit},
      T.reify(U32, table.set(ascii, tab, idx, e)), R.dfa.store(ascii, T.reify(U32, tab), idx, e), table.set.bridge(ascii, tab, idx, e)),
    Equal.cong(Array<R.Sk>, R.Dl, s => R.Dl{R.dfa.store(ascii, T.reify(U32, tab), idx, e), s, R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit},
      T.reify(R.Sk, b), C.states(ik, T.reify(R.Sk, a), k), eq))

def Learned(+a: T.Tree<R.Sk>, +d: Nat, +tab: T.Tree<U32>, +dt: Nat, +n: U32, +k: R.Sk, +ik: R.Ik,
    +hit: Bool, +ascii: Bool, +idx: U32, -got: R.Dl) -> Type:
  &b: T.Tree<R.Sk> ->
  {observed(ik, hit, idx, ascii, tab, b) == got : R.Dl} &
  A.Shape(U32, dt, table.set(ascii, tab, idx, R.dfa.entry(hit, R.ik.id(ik)))) &
  A.Shape(R.Sk, d, b) &
  C.Keys(b, U32.to_nat(R.ik.n(ik)), R.ik.keys(ik)) &
  LiveCell(U32.is_ne(R.ik.id(ik), R.seed.id()), b, U32.to_nat(R.ik.n(ik)), k, R.ik.id(ik)) &
  C.ReadFrame(a, b, n)

def learn.pack(+a: T.Tree<R.Sk>, +d: Nat, +tab: T.Tree<U32>, +dt: Nat, +n: U32, +k: R.Sk, +ik: R.Ik,
    +hit: Bool, +ascii: Bool, +idx: U32, th: A.Shape(U32, dt, tab), ch: StateChange(a, d, n, k, ik)) ->
    Learned(a, d, tab, dt, n, k, ik, hit, ascii, idx,
      R.Dl{R.dfa.store(ascii, T.reify(U32, tab), idx, R.dfa.entry(hit, R.ik.id(ik))),
        C.states(ik, T.reify(R.Sk, a), k), R.ik.keys(ik), R.ik.n(ik), R.ik.id(ik), hit}):
  (+b, eq, sh, keys, cell, frame) = ch
  +e = R.dfa.entry(hit, R.ik.id(ik))
  (b, change.record(ik, hit, idx, ascii, e, tab, a, b, k, eq), table.set.shape(ascii, dt, tab, idx, e, th), sh, keys, cell, frame)

def target(+step: R.Dt, +wb: Bool, +c: U32) -> R.Sk:
  R.dk.key(R.dk.of(wb, c), R.dt.pcs(step))

def learn.at(+a: T.Tree<R.Sk>, +d: Nat, +tab: T.Tree<U32>, +dt: Nat, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +cap: U32, +key: R.Sk,
    ta: A.Shape(U32, dt, tab), sa: A.Shape(R.Sk, d, a), dep: N.lt(d, 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    old: C.Keys(a, U32.to_nat(n), keys)) ->
    Learned(a, d, tab, dt, n, target(R.dfa.go(prog, fuel, key, Some{Chr{c}}), wb, c),
      R.dfa.ik(R.dt.hit(R.dfa.go(prog, fuel, key, Some{Chr{c}})), keys, n, cap, target(R.dfa.go(prog, fuel, key, Some{Chr{c}}), wb, c)),
      R.dt.hit(R.dfa.go(prog, fuel, key, Some{Chr{c}})), U32.is_lt(c, 128), ((id * 128) + c : U32),
      R.dfa.learn((T.reify(R.Sk, a), key), T.reify(U32, tab), keys, n, id, c, prog, fuel, wb, cap)):
  +step = R.dfa.go(prog, fuel, key, Some{Chr{c}})
  +hit = R.dt.hit(step)
  +k = target(step, wb, c)
  +ik = R.dfa.ik(hit, keys, n, cap, k)
  learn.pack(a, d, tab, dt, n, k, ik, hit, U32.is_lt(c, 128), ((id * 128) + c : U32), ta,
    change(hit, a, d, n, cap, keys, k, sa, dep, cap.fit, old))

# One production learn round leaves earlier state keys intact. Its live next
# id names the result of the uncached step; ASCII stores its encoded entry.
def learn(+a: T.Tree<R.Sk>, +d: Nat, +tab: T.Tree<U32>, +dt: Nat, +keys: R.Trie<List<&2, R.Ix>>,
    +n: U32, +id: U32, +c: U32, +prog: R.Trie<R.Inst>, +fuel: Nat, +wb: Bool, +cap: U32,
    ta: A.Shape(U32, dt, tab), sa: A.Shape(R.Sk, d, a), dep: N.lt(d, 32n), cap.fit: N.le(U32.to_nat(cap), L.pow2(d)),
    old: C.Keys(a, U32.to_nat(n), keys)) ->
    Learned(a, d, tab, dt, n, target(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{c}}), wb, c),
      R.dfa.ik(R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{c}})), keys, n, cap,
        target(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{c}}), wb, c)),
      R.dt.hit(R.dfa.go(prog, fuel, T.read(R.Sk, a, id), Some{Chr{c}})), U32.is_lt(c, 128), ((id * 128) + c : U32),
      R.dfa.learn(Array.get(R.Sk, T.reify(R.Sk, a), id), T.reify(U32, tab), keys, n, id, c, prog, fuel, wb, cap)):
  +key = T.read(R.Sk, a, id)
  +step = R.dfa.go(prog, fuel, key, Some{Chr{c}})
  +hit = R.dt.hit(step)
  +k = target(step, wb, c)
  +ik = R.dfa.ik(hit, keys, n, cap, k)
  %T.tree_get(R.Sk, a, id) :
    Learned(a, d, tab, dt, n, k, ik, hit, U32.is_lt(c, 128), ((id * 128) + c : U32),
      R.dfa.learn(_, T.reify(U32, tab), keys, n, id, c, prog, fuel, wb, cap))
  learn.at(a, d, tab, dt, keys, n, id, c, prog, fuel, wb, cap, key, ta, sa, dep, cap.fit, old)
