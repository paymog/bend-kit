import Base
import ./regex.bend as R
import ./dfa-array-proof.bend as ArrayProof
import ../bytes/canonical-model.bend as M
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed

def bits.eq(a: Bool, b: Bool, eq: {Bool.not(Bool.xor(a, b)) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(eq))
    case False{} True{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(eq))

def pcs.eq(+xs: List<&2, U32>, +ys: List<&2, U32>, +eq: {R.pcs.eq(xs, ys) == True{} : Bool}) ->
    {xs == ys : List<&2, U32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{h, t}:
      Empty.absurd({Nil{} == h <> t : List<&2, U32>}, B.false_ne_true()(eq))
    case Con{h, t} Nil{}:
      Empty.absurd({h <> t == Nil{} : List<&2, U32>}, B.false_ne_true()(eq))
    case Con{+x, +a} Con{+y, +b}:
      +p = U32.is_eq(x, y)
      +q = R.pcs.eq(a, b)
      +head = A.eq.word(x, y, M.and_left(p, q, eq))
      +tail = pcs.eq(a, b, M.and_right(p, q, eq))
      %Equal.sym(U32, x, y, head) : {_ <> a == y <> b : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, t => y <> t, a, b, tail)

def key.eq(+k: R.Sk, +j: R.Sk, +eq: {R.sk.eq(k, j) == True{} : Bool}) -> {k == j : R.Sk}:
  R.Sk{+a, +x} = k
  R.Sk{+b, +y} = j
  +p = Bool.not(Bool.xor(x, y))
  +q = R.pcs.eq(a, b)
  +done = bits.eq(x, y, M.and_left(p, q, eq))
  +pcs = pcs.eq(a, b, M.and_right(p, q, eq))
  %Equal.sym(Bool, x, y, done) : {R.Sk{a, _} == R.Sk{b, y} : R.Sk}
  Equal.cong(List<&2, U32>, R.Sk, t => R.Sk{t, y}, a, b, pcs)

# Each bucket entry names a populated slot and its exact key.
def Cell(+a: Tree.Tree<R.Sk>, +n: Nat, +k: R.Sk, +i: U32) -> Data:
  +Sigma<{U32.is_lt(i, U32.from_nat(n)) == True{} : Bool}, _ => {Tree.read(R.Sk, a, i) == k : R.Sk}>

def Bucket(+a: Tree.Tree<R.Sk>, +n: Nat, xs: List<&2, R.Ix>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Ix{k, i}, t}:
      +Sigma<Cell(a, n, k, i), _ => Bucket(a, n, t)>

def found.empty(+a: Tree.Tree<R.Sk>, +n: Nat, +k: R.Sk, hit: {U32.is_eq(R.seed.id(), R.seed.id()) == False{} : Bool}) ->
    Cell(a, n, k, R.seed.id()):
  Empty.absurd(Cell(a, n, k, R.seed.id()), B.true_ne_false()(hit))

def found.pick(ok: Bool, +a: Tree.Tree<R.Sk>, +n: Nat, +x: R.Sk, +k: R.Sk, +i: U32, +found: U32,
    cell: Cell(a, n, x, i), eq: {R.sk.eq(x, k) == ok : Bool},
    rest: {U32.is_eq(found, R.seed.id()) == False{} : Bool} -> Cell(a, n, k, found),
    hit: {U32.is_eq(Bool.pick(U32, ok, i, found), R.seed.id()) == False{} : Bool}) ->
    Cell(a, n, k, Bool.pick(U32, ok, i, found)):
  match ok:
    case True{}:
      (bound, at) = cell
      (bound, Equal.trans(R.Sk, Tree.read(R.Sk, a, i), x, k, at, key.eq(x, k, eq)))
    case False{}:
      rest(hit)

def index.find(+xs: List<&2, R.Ix>, +a: Tree.Tree<R.Sk>, +n: Nat, +k: R.Sk, h: Bucket(a, n, xs),
    hit: {U32.is_eq(R.ix.find(xs, k), R.seed.id()) == False{} : Bool}) -> Cell(a, n, k, R.ix.find(xs, k)):
  match xs:
    case Nil{}:
      found.empty(a, n, k, hit)
    case Con{R.Ix{+x, +i}, +t}:
      (cell, tail) = h
      found.pick(R.sk.eq(x, k), a, n, x, k, i, R.ix.find(t, k), cell, {==}, ok => index.find(t, a, n, k, tail, ok), hit)

def BucketMaybe(+a: Tree.Tree<R.Sk>, +n: Nat, xs: Maybe<&2, List<&2, R.Ix>>) -> Data:
  match xs:
    case None{}:
      Unit
    case Some{entries}:
      Bucket(a, n, entries)

def Keys(+a: Tree.Tree<R.Sk>, +n: Nat, keys: R.Trie<List<&2, R.Ix>>) -> Data:
  match keys:
    case R.TTip{}:
      Unit
    case R.TNode{xs, lo, hi}:
      +Sigma<BucketMaybe(a, n, xs), _ => +Sigma<Keys(a, n, lo), _ => Keys(a, n, hi)>>

def key.get(+keys: R.Trie<List<&2, R.Ix>>, here: Bool, left: Bool, +p: U32, +a: Tree.Tree<R.Sk>, +n: Nat, ok: Keys(a, n, keys)) ->
    BucketMaybe(a, n, R.trie.get(List<&2, R.Ix>, keys, here, left, p)):
  match keys:
    case R.TTip{}:
      Unit{}
    case R.TNode{_, +lo, +hi}:
      match here:
        case True{}:
          (x, (_, _)) = ok
          x
        case False{}:
          match left:
            case True{}:
              (_, (low, _)) = ok
              +p2 = U32.shr(p)
              key.get(lo, U32.is_eq(p2, 1), U32.is_even(p2), p2, a, n, low)
            case False{}:
              (_, (_, high)) = ok
              +p2 = U32.shr(p)
              key.get(hi, U32.is_eq(p2, 1), U32.is_even(p2), p2, a, n, high)

def key.at(+keys: R.Trie<List<&2, R.Ix>>, +h: U32, +a: Tree.Tree<R.Sk>, +n: Nat, ok: Keys(a, n, keys)) ->
    BucketMaybe(a, n, R.trie.at(List<&2, R.Ix>, keys, h)):
  +p = (h + 1 : U32)
  key.get(keys, U32.is_eq(p, 1), U32.is_even(p), p, a, n, ok)

def bucket.find(+bucket: Maybe<&2, List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +n: Nat, +k: R.Sk, h: BucketMaybe(a, n, bucket),
    hit: {U32.is_eq(R.intern.bucket(bucket, k), R.seed.id()) == False{} : Bool}) ->
    Cell(a, n, k, R.intern.bucket(bucket, k)):
  match bucket:
    case None{}:
      found.empty(a, n, k, hit)
    case Some{xs}:
      index.find(xs, a, n, k, h, hit)

def cell.key(+a: Tree.Tree<R.Sk>, +n: Nat, +k: R.Sk, +i: U32, h: Cell(a, n, k, i)) -> {Tree.read(R.Sk, a, i) == k : R.Sk}:
  (_, at) = h
  at

# A hit in the real hash-trie index retrieves the exact state, even when the
# bucket contains colliding hashes. This does not assume hash injectivity.
def cache.hit(+a: Tree.Tree<R.Sk>, +n: Nat, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk, ok: Keys(a, n, keys),
    hit: {U32.is_eq(R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), R.seed.id()) == False{} : Bool}) ->
    {Array.get(R.Sk, Tree.reify(R.Sk, a), R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k)) ==
      (Tree.reify(R.Sk, a), k) : Array<R.Sk> & R.Sk}:
  +h = R.sk.hash(k)
  +bucket = R.trie.at(List<&2, R.Ix>, keys, h)
  +i = R.intern.bucket(bucket, k)
  %Tree.tree_get(R.Sk, a, i) : {_ == (Tree.reify(R.Sk, a), k) : Array<R.Sk> & R.Sk}
  Equal.cong(R.Sk, Array<R.Sk> & R.Sk, v => (Tree.reify(R.Sk, a), v), Tree.read(R.Sk, a, i), k,
    cell.key(a, n, k, i, bucket.find(bucket, a, n, k, key.at(keys, h, a, n, ok), hit)))

# Reinserting an interned key in the real DFA state array changes no cell.
def cache.hit.put(+a: Tree.Tree<R.Sk>, +n: Nat, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk, ok: Keys(a, n, keys),
    hit: {U32.is_eq(R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), R.seed.id()) == False{} : Bool}) ->
    {Array.set(R.Sk, Tree.reify(R.Sk, a), R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), k) ==
      Tree.reify(R.Sk, a) : Array<R.Sk>}:
  +h = R.sk.hash(k)
  +bucket = R.trie.at(List<&2, R.Ix>, keys, h)
  +i = R.intern.bucket(bucket, k)
  ArrayProof.put.current(R.Sk, a, i, k, cell.key(a, n, k, i, bucket.find(bucket, a, n, k, key.at(keys, h, a, n, ok), hit)))

def slot.distinct.same(ok: Bool, +i: U32, +n: U32, e: {U32.is_eq(i, n) == ok : Bool},
    h: N.lt(U32.to_nat(n), U32.to_nat(i))) -> {ok == False{} : Bool}:
  match ok:
    case True{}:
      +same = A.eq.word(i, n, e)
      Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(U32.to_nat(n))(
        (%same : N.lt(U32.to_nat(n), U32.to_nat(_)); h)))
    case False{}:
      {==}

def slot.old(+i: U32, +n: U32, h: {U32.is_lt(i, U32.from_nat(U32.to_nat(n))) == True{} : Bool}) ->
    N.lt(U32.to_nat(i), U32.to_nat(n)):
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), U32.is_lt(i, n), True{},
    Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), L.u32_is_lt_nat(i, n)),
    (%L.u32_from_to_nat(n) : {U32.is_lt(i, _) == True{} : Bool}; h))

def slot.next(+i: U32, +n: Nat, fit: N.lt(n, L.pow2(32n)), h: N.lt(U32.to_nat(i), n)) ->
    {U32.is_lt(i, U32.from_nat(n)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(i, U32.from_nat(n)), Nat.is_lt(U32.to_nat(i), U32.to_nat(U32.from_nat(n))), True{},
    L.u32_is_lt_nat(i, U32.from_nat(n)),
    (%Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, L.u32_to_from_nat(n, fit)) : {Nat.is_lt(U32.to_nat(i), _) == True{} : Bool}; h))

def slot.fit(+d: Nat, +n: U32, dep: N.lt(d, 32n), room: N.lt(U32.to_nat(n), L.pow2(d))) ->
    N.lt(1n+U32.to_nat(n), L.pow2(32n)):
  N.lt_of_le_of_lt(1n+U32.to_nat(n), L.pow2(d), L.pow2(32n),
    N.succ_le_of_lt(U32.to_nat(n), L.pow2(d), room), Field.pow2_lt(d, 32n, dep))

def cell.grow(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk, +i: U32, +x: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: Cell(a, U32.to_nat(n), x, i)) -> Cell(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), x, i):
  (old_bound, eq) = old
  +lo = slot.old(i, n, old_bound)
  +b = U32.to_nat(i)
  +top = U32.to_nat(n)
  (slot.next(i, 1n+top, slot.fit(d, n, dep, room), N.lt_trans(b, top, 1n+top, lo, N.lt_succ_self(top))),
   Equal.trans(R.Sk, Tree.read(R.Sk, ArrayProof.put(R.Sk, a, n, k), i), Tree.read(R.Sk, a, i), x,
     ArrayProof.put.other(R.Sk, d, a, n, i, k, shape, dep, room, N.lt_trans(b, top, L.pow2(d), lo, room),
       slot.distinct.same(U32.is_eq(n, i), n, i, {==}, lo)), eq))

def bucket.grow(+xs: List<&2, R.Ix>, +a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: Bucket(a, U32.to_nat(n), xs)) -> Bucket(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{R.Ix{+x, +i}, +t}:
      (head, tail) = old
      (cell.grow(a, d, n, k, i, x, shape, dep, room, head),
       bucket.grow(t, a, d, n, k, shape, dep, room, tail))

def maybe.grow(+xs: Maybe<&2, List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: BucketMaybe(a, U32.to_nat(n), xs)) -> BucketMaybe(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), xs):
  match xs:
    case None{}:
      Unit{}
    case Some{t}:
      bucket.grow(t, a, d, n, k, shape, dep, room, old)

def keys.grow(+keys: R.Trie<List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: Keys(a, U32.to_nat(n), keys)) -> Keys(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), keys):
  match keys:
    case R.TTip{}:
      Unit{}
    case R.TNode{+xs, +l, +r}:
      (bucket, (lo, hi)) = old
      (maybe.grow(xs, a, d, n, k, shape, dep, room, bucket),
        (keys.grow(l, a, d, n, k, shape, dep, room, lo), keys.grow(r, a, d, n, k, shape, dep, room, hi)))

def keys.put(+f: Nat, +keys: R.Trie<List<&2, R.Ix>>, here: Bool, left: Bool, +p: U32, +xs: List<&2, R.Ix>,
    +a: Tree.Tree<R.Sk>, +n: Nat, ok: Keys(a, n, keys), bucket: Bucket(a, n, xs)) ->
    Keys(a, n, R.trie.put(List<&2, R.Ix>, f, keys, here, left, p, xs)):
  match f keys here left:
    case 0n _ _ _:
      ok
    case 1n+f R.TTip{} True{} _:
      (bucket, (Unit{}, Unit{}))
    case 1n++f R.TTip{} False{} True{}:
      +p2 = U32.shr(p)
      (Unit{}, (keys.put(f, R.TTip{}, U32.is_eq(p2, 1), U32.is_even(p2), p2, xs, a, n, Unit{}, bucket), Unit{}))
    case 1n++f R.TTip{} False{} False{}:
      +p2 = U32.shr(p)
      (Unit{}, (Unit{}, keys.put(f, R.TTip{}, U32.is_eq(p2, 1), U32.is_even(p2), p2, xs, a, n, Unit{}, bucket)))
    case 1n+f R.TNode{x, l, r} True{} _:
      (_, (lo, hi)) = ok
      (bucket, (lo, hi))
    case 1n++f R.TNode{x, +l, r} False{} True{}:
      (current, (lo, hi)) = ok
      +p2 = U32.shr(p)
      (current, (keys.put(f, l, U32.is_eq(p2, 1), U32.is_even(p2), p2, xs, a, n, lo, bucket), hi))
    case 1n++f R.TNode{x, l, +r} False{} False{}:
      (current, (lo, hi)) = ok
      +p2 = U32.shr(p)
      (current, (lo, keys.put(f, r, U32.is_eq(p2, 1), U32.is_even(p2), p2, xs, a, n, hi, bucket)))

def bucket.add(+xs: Maybe<&2, List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +n: U32, +k: R.Sk,
    +fit: N.lt(1n+U32.to_nat(n), L.pow2(32n)),
    old: BucketMaybe(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), xs)) ->
    Bucket(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), R.intern.add(xs, k, n)):
  match xs:
    case None{}:
      ((slot.next(n, 1n+U32.to_nat(n), fit, N.lt_succ_self(U32.to_nat(n))), ArrayProof.put.same(R.Sk, a, n, k)), Unit{})
    case Some{t}:
      ((slot.next(n, 1n+U32.to_nat(n), fit, N.lt_succ_self(U32.to_nat(n))), ArrayProof.put.same(R.Sk, a, n, k)), old)

# The miss branch appends at the first unused state slot. Existing index
# entries still resolve to their old keys, including entries in this bucket.
def cache.insert(+keys: R.Trie<List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk,
    shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    +old: Keys(a, U32.to_nat(n), keys)) ->
    Keys(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), R.ik.keys(R.intern.if(True{}, R.seed.id(), keys, n, k, R.sk.hash(k)))):
  +a2 = ArrayProof.put(R.Sk, a, n, k)
  +n2 : Nat = 1n+U32.to_nat(n)
  +h = R.sk.hash(k)
  +p = (h + 1 : U32)
  +xs = R.trie.at(List<&2, R.Ix>, keys, h)
  +grown = keys.grow(keys, a, d, n, k, shape, dep, room, old)
  keys.put(32n, keys, U32.is_eq(p, 1), U32.is_even(p), p, R.intern.add(xs, k, n), a2, n2,
    grown, bucket.add(xs, a, n, k, slot.fit(d, n, dep, room), key.at(keys, h, a2, n2, grown)))

def states(+ik: R.Ik, a: Array<R.Sk>, +k: R.Sk) -> Array<R.Sk>:
  +id = R.ik.id(ik)
  R.dfa.put(U32.is_ne(id, R.seed.id()), a, id, k)

type FrameKind is Data:
  Keep{}
  Add{depth: Nat, key: R.Sk}

def FrameFact(kind: FrameKind, +a: Tree.Tree<R.Sk>, +b: Tree.Tree<R.Sk>, +n: U32) -> Data:
  match kind:
    case Keep{}:
      {b == a : Tree.Tree<R.Sk>}
    case Add{+d, +k}:
      +Sigma<{b == ArrayProof.put(R.Sk, a, n, k) : Tree.Tree<R.Sk>}, _ =>
      +Sigma<ArrayProof.Shape(R.Sk, d, a), _ =>
      +Sigma<N.lt(d, 32n), _ => N.lt(U32.to_nat(n), L.pow2(d))>>>

def ReadFrame(+a: Tree.Tree<R.Sk>, +b: Tree.Tree<R.Sk>, +n: U32) -> Data:
  +Sigma<FrameKind, kind => FrameFact(kind, a, b, n)>

def frame.read.at(kind: FrameKind, +a: Tree.Tree<R.Sk>, +b: Tree.Tree<R.Sk>, +n: U32, +i: U32,
    +lo: N.lt(U32.to_nat(i), U32.to_nat(n)), fact: FrameFact(kind, a, b, n)) ->
    {Tree.read(R.Sk, b, i) == Tree.read(R.Sk, a, i) : R.Sk}:
  match kind:
    case Keep{}:
      Equal.cong(Tree.Tree<R.Sk>, R.Sk, t => Tree.read(R.Sk, t, i), b, a, fact)
    case Add{+d, +k}:
      (eq, (shape, (dep, +room))) = fact
      %Equal.sym(Tree.Tree<R.Sk>, b, ArrayProof.put(R.Sk, a, n, k), eq) :
        {Tree.read(R.Sk, _, i) == Tree.read(R.Sk, a, i) : R.Sk}
      ArrayProof.put.other(R.Sk, d, a, n, i, k, shape, dep, room,
        N.lt_trans(U32.to_nat(i), U32.to_nat(n), L.pow2(d), lo, room),
        slot.distinct.same(U32.is_eq(n, i), n, i, {==}, lo))

def frame.read(+a: Tree.Tree<R.Sk>, +b: Tree.Tree<R.Sk>, +n: U32, +i: U32,
    lo: N.lt(U32.to_nat(i), U32.to_nat(n)), frame: ReadFrame(a, b, n)) ->
    {Tree.read(R.Sk, b, i) == Tree.read(R.Sk, a, i) : R.Sk}:
  (kind, fact) = frame
  frame.read.at(kind, a, b, n, i, lo, fact)

def Interned(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +k: R.Sk, +ik: R.Ik) -> Type:
  &b: Tree.Tree<R.Sk> ->
  {Tree.reify(R.Sk, b) == states(ik, Tree.reify(R.Sk, a), k) : Array<R.Sk>} &
  ArrayProof.Shape(R.Sk, d, b) &
  Keys(b, U32.to_nat(R.ik.n(ik)), R.ik.keys(ik)) &
  Cell(b, U32.to_nat(R.ik.n(ik)), k, R.ik.id(ik)) &
  ReadFrame(a, b, n)


def states.write(+ik: R.Ik, +a: Tree.Tree<R.Sk>, +k: R.Sk,
    live: {U32.is_ne(R.ik.id(ik), R.seed.id()) == True{} : Bool}) ->
    {states(ik, Tree.reify(R.Sk, a), k) == Array.set(R.Sk, Tree.reify(R.Sk, a), R.ik.id(ik), k) : Array<R.Sk>}:
  %Equal.sym(Bool, U32.is_ne(R.ik.id(ik), R.seed.id()), True{}, live) :
    {R.dfa.put(_, Tree.reify(R.Sk, a), R.ik.id(ik), k) == Array.set(R.Sk, Tree.reify(R.Sk, a), R.ik.id(ik), k) : Array<R.Sk>}
  {==}

def intern.miss.pack(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +next: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    live: {U32.is_ne(n, R.seed.id()) == True{} : Bool},
    fresh: Keys(ArrayProof.put(R.Sk, a, n, k), 1n+U32.to_nat(n), next)) ->
    Interned(a, d, n, k, R.Ik{next, (n + 1 : U32), n}):
  +ik = {R.Ik{next, (n + 1 : U32), n} : R.Ik}
  +bound = slot.fit(d, n, dep, room)
  +size = Packed.add_one_nat(n, bound)
  (ArrayProof.put(R.Sk, a, n, k),
    Equal.trans(Array<R.Sk>, Tree.reify(R.Sk, ArrayProof.put(R.Sk, a, n, k)), Array.set(R.Sk, Tree.reify(R.Sk, a), n, k),
      states(ik, Tree.reify(R.Sk, a), k), ArrayProof.put.bridge(R.Sk, a, n, k),
      Equal.sym(Array<R.Sk>, states(ik, Tree.reify(R.Sk, a), k), Array.set(R.Sk, Tree.reify(R.Sk, a), n, k), states.write(ik, a, k, live))),
    ArrayProof.put.shape(R.Sk, d, a, n, k, shape),
    (%Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), size) : Keys(ArrayProof.put(R.Sk, a, n, k), _, next); fresh),
    (%Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), size) : Cell(ArrayProof.put(R.Sk, a, n, k), _, k, n);
      (slot.next(n, 1n+U32.to_nat(n), bound, N.lt_succ_self(U32.to_nat(n))), ArrayProof.put.same(R.Sk, a, n, k))),
    (Add{d, k}, ({==}, (shape, (dep, room)))))

def intern.miss(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    +shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    live: {U32.is_ne(n, R.seed.id()) == True{} : Bool}, old: Keys(a, U32.to_nat(n), keys)) ->
    Interned(a, d, n, k, R.intern.if(True{}, R.seed.id(), keys, n, k, R.sk.hash(k))):
  +next = R.ik.keys(R.intern.if(True{}, R.seed.id(), keys, n, k, R.sk.hash(k)))
  intern.miss.pack(a, d, n, next, k, shape, dep, room, live, cache.insert(keys, a, d, n, k, shape, dep, room, old))

def slot.zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+m:
      False{}

def slot.live.if(same: Bool, +n: U32, eq: {U32.is_eq(n, R.seed.id()) == same : Bool},
    fit: N.lt(1n+U32.to_nat(n), L.pow2(32n))) -> {Bool.not(same) == True{} : Bool}:
  match same:
    case True{}:
      +inc = Equal.cong(U32, U32, x => U32.inc(x), n, R.seed.id(), A.eq.word(n, R.seed.id(), eq))
      +zero = Equal.cong(U32, Bool, x => slot.zero(U32.to_nat(x)), U32.inc(n), 0, inc)
      +succ = Equal.cong(Nat, Bool, x => slot.zero(x), U32.to_nat(U32.inc(n)), 1n+U32.to_nat(n), L.u32_inc_nat(n, fit))
      Equal.trans(Bool, False{}, slot.zero(U32.to_nat(U32.inc(n))), True{},
        Equal.sym(Bool, slot.zero(U32.to_nat(U32.inc(n))), False{}, succ), zero)
    case False{}:
      {==}

def intern.hit(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: ArrayProof.Shape(R.Sk, d, a), +old: Keys(a, U32.to_nat(n), keys),
    +hit: {U32.is_eq(R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), R.seed.id()) == False{} : Bool}) ->
    Interned(a, d, n, k, R.intern.if(False{}, R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), keys, n, k, R.sk.hash(k))):
  +bucket = R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k))
  +id = R.intern.bucket(bucket, k)
  +ik = R.intern.if(False{}, id, keys, n, k, R.sk.hash(k))
  +live = Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_eq(id, R.seed.id()), False{}, hit)
  (a,
    Equal.sym(Array<R.Sk>, states(ik, Tree.reify(R.Sk, a), k), Tree.reify(R.Sk, a),
      Equal.trans(Array<R.Sk>, states(ik, Tree.reify(R.Sk, a), k), Array.set(R.Sk, Tree.reify(R.Sk, a), id, k), Tree.reify(R.Sk, a),
        states.write(ik, a, k, live), cache.hit.put(a, U32.to_nat(n), keys, k, old, hit))),
    shape, old, bucket.find(bucket, a, U32.to_nat(n), k, key.at(keys, R.sk.hash(k), a, U32.to_nat(n), old), hit),
    (Keep{}, {==}))

def intern.in.room.if(miss: Bool, +a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: ArrayProof.Shape(R.Sk, d, a), +dep: N.lt(d, 32n), +room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: Keys(a, U32.to_nat(n), keys),
    e: {U32.is_eq(R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), R.seed.id()) == miss : Bool}) ->
    Interned(a, d, n, k, R.intern.if(miss, R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), keys, n, k, R.sk.hash(k))):
  match miss:
    case True{}:
      intern.miss(a, d, n, keys, k, shape, dep, room,
        slot.live.if(U32.is_eq(n, R.seed.id()), n, {==}, slot.fit(d, n, dep, room)), old)
    case False{}:
      intern.hit(a, d, n, keys, k, shape, old, e)

# Whether intern finds an existing id or adds one, its state write preserves
# populated slots and the resulting id names the requested key.
def intern.in.room(+a: Tree.Tree<R.Sk>, +d: Nat, +n: U32, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk,
    shape: ArrayProof.Shape(R.Sk, d, a), dep: N.lt(d, 32n), room: N.lt(U32.to_nat(n), L.pow2(d)),
    old: Keys(a, U32.to_nat(n), keys)) -> Interned(a, d, n, k, R.intern.full(True{}, keys, n, k)):
  +id = R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k)
  intern.in.room.if(U32.is_eq(id, R.seed.id()), a, d, n, keys, k, shape, dep, room, old, {==})
