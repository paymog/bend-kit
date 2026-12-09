import Base
import ./regex.bend as R
import ../bytes/canonical-model.bend as M
import ../encoding/utf8-arithmetic-proof.bend as A
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/bool.bend as B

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

# Each bucket entry names the exact key stored in the state array.
def Bucket(+a: Tree.Tree<R.Sk>, xs: List<&2, R.Ix>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{R.Ix{k, i}, t}:
      +Sigma<{Tree.read(R.Sk, a, i) == k : R.Sk}, _ => Bucket(a, t)>

def found.empty(+a: Tree.Tree<R.Sk>, +k: R.Sk, hit: {U32.is_eq(R.seed.id(), R.seed.id()) == False{} : Bool}) ->
    {Tree.read(R.Sk, a, R.seed.id()) == k : R.Sk}:
  Empty.absurd({Tree.read(R.Sk, a, R.seed.id()) == k : R.Sk}, B.true_ne_false()(hit))

def found.pick(ok: Bool, +a: Tree.Tree<R.Sk>, +x: R.Sk, +k: R.Sk, +i: U32, +found: U32,
    cell: {Tree.read(R.Sk, a, i) == x : R.Sk}, eq: {R.sk.eq(x, k) == ok : Bool},
    rest: {U32.is_eq(found, R.seed.id()) == False{} : Bool} -> {Tree.read(R.Sk, a, found) == k : R.Sk},
    hit: {U32.is_eq(Bool.pick(U32, ok, i, found), R.seed.id()) == False{} : Bool}) ->
    {Tree.read(R.Sk, a, Bool.pick(U32, ok, i, found)) == k : R.Sk}:
  match ok:
    case True{}:
      Equal.trans(R.Sk, Tree.read(R.Sk, a, i), x, k, cell, key.eq(x, k, eq))
    case False{}:
      rest(hit)

def index.find(+xs: List<&2, R.Ix>, +a: Tree.Tree<R.Sk>, +k: R.Sk, h: Bucket(a, xs),
    hit: {U32.is_eq(R.ix.find(xs, k), R.seed.id()) == False{} : Bool}) -> {Tree.read(R.Sk, a, R.ix.find(xs, k)) == k : R.Sk}:
  match xs:
    case Nil{}:
      found.empty(a, k, hit)
    case Con{R.Ix{+x, +i}, +t}:
      (cell, tail) = h
      found.pick(R.sk.eq(x, k), a, x, k, i, R.ix.find(t, k), cell, {==}, ok => index.find(t, a, k, tail, ok), hit)

def BucketMaybe(+a: Tree.Tree<R.Sk>, xs: Maybe<&2, List<&2, R.Ix>>) -> Data:
  match xs:
    case None{}:
      Unit
    case Some{entries}:
      Bucket(a, entries)

def Keys(+a: Tree.Tree<R.Sk>, keys: R.Trie<List<&2, R.Ix>>) -> Data:
  match keys:
    case R.TTip{}:
      Unit
    case R.TNode{xs, lo, hi}:
      +Sigma<BucketMaybe(a, xs), _ => +Sigma<Keys(a, lo), _ => Keys(a, hi)>>

def key.get(+keys: R.Trie<List<&2, R.Ix>>, here: Bool, left: Bool, +n: U32, +a: Tree.Tree<R.Sk>, ok: Keys(a, keys)) ->
    BucketMaybe(a, R.trie.get(List<&2, R.Ix>, keys, here, left, n)):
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
              +n2 = U32.shr(n)
              key.get(lo, U32.is_eq(n2, 1), U32.is_even(n2), n2, a, low)
            case False{}:
              (_, (_, high)) = ok
              +n2 = U32.shr(n)
              key.get(hi, U32.is_eq(n2, 1), U32.is_even(n2), n2, a, high)

def key.at(+keys: R.Trie<List<&2, R.Ix>>, +h: U32, +a: Tree.Tree<R.Sk>, ok: Keys(a, keys)) ->
    BucketMaybe(a, R.trie.at(List<&2, R.Ix>, keys, h)):
  +n = (h + 1 : U32)
  key.get(keys, U32.is_eq(n, 1), U32.is_even(n), n, a, ok)

def bucket.find(+bucket: Maybe<&2, List<&2, R.Ix>>, +a: Tree.Tree<R.Sk>, +k: R.Sk, h: BucketMaybe(a, bucket),
    hit: {U32.is_eq(R.intern.bucket(bucket, k), R.seed.id()) == False{} : Bool}) ->
    {Tree.read(R.Sk, a, R.intern.bucket(bucket, k)) == k : R.Sk}:
  match bucket:
    case None{}:
      found.empty(a, k, hit)
    case Some{xs}:
      index.find(xs, a, k, h, hit)

# A hit in the real hash-trie index retrieves the exact state, even when the
# bucket contains colliding hashes. This does not assume hash injectivity.
def cache.hit(+a: Tree.Tree<R.Sk>, +keys: R.Trie<List<&2, R.Ix>>, +k: R.Sk, ok: Keys(a, keys),
    hit: {U32.is_eq(R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k), R.seed.id()) == False{} : Bool}) ->
    {Array.get(R.Sk, Tree.reify(R.Sk, a), R.intern.bucket(R.trie.at(List<&2, R.Ix>, keys, R.sk.hash(k)), k)) ==
      (Tree.reify(R.Sk, a), k) : Array<R.Sk> & R.Sk}:
  +h = R.sk.hash(k)
  +bucket = R.trie.at(List<&2, R.Ix>, keys, h)
  +i = R.intern.bucket(bucket, k)
  %Tree.tree_get(R.Sk, a, i) : {_ == (Tree.reify(R.Sk, a), k) : Array<R.Sk> & R.Sk}
  Equal.cong(R.Sk, Array<R.Sk> & R.Sk, v => (Tree.reify(R.Sk, a), v), Tree.read(R.Sk, a, i), k,
    bucket.find(bucket, a, k, key.at(keys, h, a, ok), hit))
