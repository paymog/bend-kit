import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as A
import ./dfa-cache-proof.bend as C
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# The three idle states use their preceding-character kind as the state id.
def idle(+i: U32) -> R.Sk:
  R.dk.key(i, Nil{})

def initial0(+d: Nat) -> T.Tree<R.Sk>:
  A.fill(R.Sk, d, idle(0))

def initial1(+d: Nat) -> T.Tree<R.Sk>:
  A.put(R.Sk, initial0(d), 0, idle(0))

def initial2(+d: Nat) -> T.Tree<R.Sk>:
  A.put(R.Sk, initial1(d), 1, idle(1))

def initial(+d: Nat) -> T.Tree<R.Sk>:
  A.put(R.Sk, initial2(d), 2, idle(2))

def initial.shape1(+d: Nat) -> A.Shape(R.Sk, d, initial1(d)):
  A.put.shape(R.Sk, d, initial0(d), 0, idle(0), A.fill.shape(R.Sk, d, idle(0)))

def initial.shape2(+d: Nat) -> A.Shape(R.Sk, d, initial2(d)):
  A.put.shape(R.Sk, d, initial1(d), 1, idle(1), initial.shape1(d))

def initial.shape(+d: Nat) -> A.Shape(R.Sk, d, initial(d)):
  A.put.shape(R.Sk, d, initial2(d), 2, idle(2), initial.shape2(d))

def initial.array1(+d: Nat) -> {T.reify(R.Sk, initial1(d)) == Array.new(R.Sk, d, idle(0)) : Array<R.Sk>}:
  +a = initial0(d)
  Equal.trans(Array<R.Sk>, T.reify(R.Sk, initial1(d)), Array.set(R.Sk, T.reify(R.Sk, a), 0, idle(0)), Array.new(R.Sk, d, idle(0)),
    A.put.bridge(R.Sk, a, 0, idle(0)),
    Equal.trans(Array<R.Sk>, Array.set(R.Sk, T.reify(R.Sk, a), 0, idle(0)), T.reify(R.Sk, a), Array.new(R.Sk, d, idle(0)),
      A.put.current(R.Sk, a, 0, idle(0), A.fill.read(R.Sk, d, idle(0), 0)), A.fill.bridge(R.Sk, d, idle(0))))

def initial.array2(+d: Nat) -> {T.reify(R.Sk, initial2(d)) == Array.set(R.Sk, Array.new(R.Sk, d, idle(0)), 1, idle(1)) : Array<R.Sk>}:
  Equal.trans(Array<R.Sk>, T.reify(R.Sk, initial2(d)), Array.set(R.Sk, T.reify(R.Sk, initial1(d)), 1, idle(1)),
    Array.set(R.Sk, Array.new(R.Sk, d, idle(0)), 1, idle(1)), A.put.bridge(R.Sk, initial1(d), 1, idle(1)),
    Equal.cong(Array<R.Sk>, Array<R.Sk>, w => Array.set(R.Sk, w, 1, idle(1)), T.reify(R.Sk, initial1(d)), Array.new(R.Sk, d, idle(0)), initial.array1(d)))

def initial.array(+d: Nat) -> {T.reify(R.Sk, initial(d)) == R.dk.sts(d) : Array<R.Sk>}:
  Equal.trans(Array<R.Sk>, T.reify(R.Sk, initial(d)), Array.set(R.Sk, T.reify(R.Sk, initial2(d)), 2, idle(2)), R.dk.sts(d),
    A.put.bridge(R.Sk, initial2(d), 2, idle(2)),
    Equal.cong(Array<R.Sk>, Array<R.Sk>, w => Array.set(R.Sk, w, 2, idle(2)), T.reify(R.Sk, initial2(d)),
      Array.set(R.Sk, Array.new(R.Sk, d, idle(0)), 1, idle(1)), initial.array2(d)))

def insert(+keys: R.Trie<List<&2, R.Ix>>, +i: U32) -> R.Trie<List<&2, R.Ix>>:
  +k = idle(i)
  R.ik.keys(R.intern.if(True{}, R.seed.id(), keys, i, k, R.sk.hash(k)))

def keys1() -> R.Trie<List<&2, R.Ix>>:
  insert(R.TTip{}, 0)

def keys2() -> R.Trie<List<&2, R.Ix>>:
  insert(keys1(), 1)

def keys3() -> R.Trie<List<&2, R.Ix>>:
  insert(keys2(), 2)

def index1(+d: Nat, +hd: N.lt(d, 32n), h: N.lt(2n, L.pow2(d))) -> C.Keys(initial1(d), 1n, keys1()):
  C.cache.insert(R.TTip{}, initial0(d), d, 0, idle(0), A.fill.shape(R.Sk, d, idle(0)), hd,
    N.lt_trans(0n, 2n, L.pow2(d), {==}, h), Unit{})

def index2(+d: Nat, +hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d))) -> C.Keys(initial2(d), 2n, keys2()):
  C.cache.insert(keys1(), initial1(d), d, 1, idle(1), initial.shape1(d), hd,
    N.lt_trans(1n, 2n, L.pow2(d), {==}, h), index1(d, hd, h))

def index3(+d: Nat, +hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d))) -> C.Keys(initial(d), 3n, keys3()):
  C.cache.insert(keys2(), initial2(d), d, 2, idle(2), initial.shape2(d), hd, h, index2(d, hd, h))

def seeded.index(+yes0: Bool, +yes1: Bool, +yes2: Bool) -> R.Trie<List<&2, R.Ix>>:
  R.ik.keys(R.intern.full(yes2, R.ik.keys(R.intern.full(yes1, R.ik.keys(R.intern.full(yes0, R.TTip{}, 0, idle(0))), 1, idle(1))), 2, idle(2)))

def index.bridge(+cap: U32, h0: {U32.is_lt(0, cap) == True{} : Bool},
    h1: {U32.is_lt(1, cap) == True{} : Bool}, h2: {U32.is_lt(2, cap) == True{} : Bool}) ->
    {R.dk.keys(cap) == keys3() : R.Trie<List<&2, R.Ix>>}:
  %Equal.sym(Bool, U32.is_lt(0, cap), True{}, h0) : {seeded.index(_, U32.is_lt(1, cap), U32.is_lt(2, cap)) == keys3() : R.Trie<List<&2, R.Ix>>}
  %Equal.sym(Bool, U32.is_lt(1, cap), True{}, h1) : {seeded.index(True{}, _, U32.is_lt(2, cap)) == keys3() : R.Trie<List<&2, R.Ix>>}
  %Equal.sym(Bool, U32.is_lt(2, cap), True{}, h2) : {seeded.index(True{}, True{}, _) == keys3() : R.Trie<List<&2, R.Ix>>}
  {==}

def initial.index(+d: Nat, +cap: U32, hd: N.lt(d, 32n), h: N.lt(2n, L.pow2(d)),
    h0: {U32.is_lt(0, cap) == True{} : Bool}, h1: {U32.is_lt(1, cap) == True{} : Bool}, h2: {U32.is_lt(2, cap) == True{} : Bool}) ->
    C.Keys(initial(d), 3n, R.dk.keys(cap)):
  %Equal.sym(R.Trie<List<&2, R.Ix>>, R.dk.keys(cap), keys3(), index.bridge(cap, h0, h1, h2)) : C.Keys(initial(d), 3n, _)
  index3(d, hd, h)

def Layout(+d: Nat, +dt: Nat, +cap: U32) -> Data:
  +Sigma<N.lt(d, 32n), _ =>
  +Sigma<N.lt(dt, 32n), _ =>
  +Sigma<{dt == Nat.add(d, 7n) : Nat}, _ =>
  +Sigma<{U32.to_nat(cap) == L.pow2(d) : Nat}, _ =>
  +Sigma<N.lt(2n, L.pow2(d)), _ =>
  +Sigma<{U32.is_lt(0, cap) == True{} : Bool}, _ =>
  +Sigma<{U32.is_lt(1, cap) == True{} : Bool}, _ =>
    {U32.is_lt(2, cap) == True{} : Bool}>>>>>>>

def layout.if(short: Bool, medium: Bool) ->
    Layout(Bool.pick(Nat, short, 3n, Bool.pick(Nat, medium, 6n, 10n)),
      Bool.pick(Nat, short, 10n, Bool.pick(Nat, medium, 13n, 17n)),
      Bool.pick(U32, short, 8, Bool.pick(U32, medium, 64, 1024))):
  match short medium:
    case True{} _:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))
    case False{} True{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))
    case False{} False{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))

def layout(+len: U32) -> Layout(R.dk.depth(len), R.dk.tab(len), R.dk.cap(len)):
  layout.if(U32.is_lt(len, 4096), U32.is_lt(len, 65536))

def initial.index.for(+len: U32, h: Layout(R.dk.depth(len), R.dk.tab(len), R.dk.cap(len))) ->
    C.Keys(initial(R.dk.depth(len)), 3n, R.dk.keys(R.dk.cap(len))):
  (hd, (_, (_, (_, (h2, (a, (b, c))))))) = h
  initial.index(R.dk.depth(len), R.dk.cap(len), hd, h2, a, b, c)

def idle.read0(+d: Nat, +hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d))) ->
    {T.read(R.Sk, initial(d), 0) == idle(0) : R.Sk}:
  +h0 = N.lt_trans(0n, 2n, L.pow2(d), {==}, h)
  +h1 = N.lt_trans(1n, 2n, L.pow2(d), {==}, h)
  Equal.trans(R.Sk, T.read(R.Sk, initial(d), 0), T.read(R.Sk, initial2(d), 0), idle(0),
    A.put.other(R.Sk, d, initial2(d), 2, 0, idle(2), initial.shape2(d), hd, h, h0, {==}),
    Equal.trans(R.Sk, T.read(R.Sk, initial2(d), 0), T.read(R.Sk, initial1(d), 0), idle(0),
      A.put.other(R.Sk, d, initial1(d), 1, 0, idle(1), initial.shape1(d), hd, h1, h0, {==}),
      A.put.same(R.Sk, initial0(d), 0, idle(0))))

def idle.read1(+d: Nat, hd: N.lt(d, 32n), +h: N.lt(2n, L.pow2(d))) ->
    {T.read(R.Sk, initial(d), 1) == idle(1) : R.Sk}:
  Equal.trans(R.Sk, T.read(R.Sk, initial(d), 1), T.read(R.Sk, initial2(d), 1), idle(1),
    A.put.other(R.Sk, d, initial2(d), 2, 1, idle(2), initial.shape2(d), hd, h,
      N.lt_trans(1n, 2n, L.pow2(d), {==}, h), {==}),
    A.put.same(R.Sk, initial1(d), 1, idle(1)))

def idle.read2(+d: Nat) -> {T.read(R.Sk, initial(d), 2) == idle(2) : R.Sk}:
  A.put.same(R.Sk, initial2(d), 2, idle(2))
