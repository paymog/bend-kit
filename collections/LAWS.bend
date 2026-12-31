import Base
import ./omap.bend as O
import ./hmap.bend as M
import ./vec.bend as V
import ./deque.bend as D
import ./heap.bend as H
import ./order.bend as Order
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./heap-order-proof.bend as HeapOrder
import ./heap-inventory-proof.bend as HeapInv
import ./vec-list-model.bend as VecList
import ./aheap-history.bend as History
import bend-mathlib@0.8.0.0/nat.bend as NatProof

law oset_to_list:
  {O.OSet.to_list(U32,
     O.OSet.add(~U32, ~U32.cmp, O.OSet.add(~U32, ~U32.cmp,
       O.OSet.add(~U32, ~U32.cmp, O.OSet.new(U32), 3), 1), 3))
   == [1, 3] : List<&2, U32>}

law oset_has_del:
  {O.OSet.has(~U32, ~U32.cmp,
     O.OSet.del(~U32, ~U32.cmp, O.OSet.add(~U32, ~U32.cmp, O.OSet.new(U32), 3), 3), 3)
   == False{} : Bool}

# The laws below hold for every comparator that is a total order, with EQ
# meaning equal keys.
def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def above(~K: Data, ~cmp: K -> K -> Cmp, lb: Maybe<&2, K>, +k: K) -> Bool:
  match lb:
    case None{}:
      True{}
    case Some{b}:
      Cmp.is_lt(cmp(b, k))

def below(~K: Data, ~cmp: K -> K -> Cmp, ub: Maybe<&2, K>, +k: K) -> Bool:
  match ub:
    case None{}:
      True{}
    case Some{b}:
      Cmp.is_lt(cmp(k, b))

# Every key of m lies strictly between the bounds, in search-tree order.
def bounded(
  ~K: Data, ~V: Data, ~cmp: K -> K -> Cmp, m: O.OMap<K, V>, +lb: Maybe<&2, K>,
  +ub: Maybe<&2, K>
) -> Bool:
  match m:
    case O.OTip{}:
      True{}
    case O.OBin{s, +k, v, lo, hi}:
      above(~K, ~cmp, lb, k) && below(~K, ~cmp, ub, k)
        && bounded(~K, ~V, ~cmp, lo, lb, Some{k})
        && bounded(~K, ~V, ~cmp, hi, Some{k}, ub)

def searchtree(~K: Data, ~V: Data, ~cmp: K -> K -> Cmp, m: O.OMap<K, V>) -> Bool:
  bounded(~K, ~V, ~cmp, m, None{}, None{})

def sorted.go(~K: Data, ~cmp: K -> K -> Cmp, xs: List<&2, K>, +prev: K) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      Cmp.is_lt(cmp(prev, h)) && sorted.go(~K, ~cmp, t, h)

def sorted(~K: Data, ~cmp: K -> K -> Cmp, xs: List<&2, K>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      sorted.go(~K, ~cmp, t, h)

law omap_put_searchtree:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k: K
  for +v: V
  {searchtree(~K, ~V, ~cmp, O.OMap.put(~K, ~V, ~cmp, m, k, v)) == True{} : Bool}

law omap_del_searchtree:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k: K
  {searchtree(~K, ~V, ~cmp, O.OMap.del(~K, ~V, ~cmp, m, k)) == True{} : Bool}

law omap_searchtree_keys_sorted:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  {sorted(~K, ~cmp, O.OMap.keys(K, V, m)) == True{} : Bool}

law omap_get_put_same:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k: K
  for +v: V
  {O.OMap.get(~K, ~V, ~cmp, O.OMap.put(~K, ~V, ~cmp, m, k, v), k) == Some{v} : Maybe<&2, V>}

law omap_get_put_other_key:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k2: K
  for +k: K
  for ne: {cmp(k2, k) != EQ{} : Cmp}
  for +v: V
  {O.OMap.get(~K, ~V, ~cmp, O.OMap.put(~K, ~V, ~cmp, m, k2, v), k)
   == O.OMap.get(~K, ~V, ~cmp, m, k) : Maybe<&2, V>}

law omap_get_del_same:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k: K
  {O.OMap.get(~K, ~V, ~cmp, O.OMap.del(~K, ~V, ~cmp, m, k), k) == None{} : Maybe<&2, V>}

law omap_get_del_other_key:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {cmp(x, y) == LT{} : Cmp} -> {cmp(y, z) == LT{} : Cmp} -> {cmp(x, z) == LT{} : Cmp}
  for m: O.OMap<K, V>
  for tree: {searchtree(~K, ~V, ~cmp, m) == True{} : Bool}
  for +k2: K
  for +k: K
  for ne: {cmp(k2, k) != EQ{} : Cmp}
  {O.OMap.get(~K, ~V, ~cmp, O.OMap.del(~K, ~V, ~cmp, m, k2), k)
   == O.OMap.get(~K, ~V, ~cmp, m, k) : Maybe<&2, V>}

# Order.string is a total order with EQ meaning equal strings: it meets the
# refl, eq, flip and trans facts that the OMap laws above take. It answers for
# every pair, so it is total; flip makes it antisymmetric.
law order_string_refl:
  for x: String
  {Order.string(x, x) == EQ{} : Cmp}

law order_string_eq:
  for x: String
  for y: String
  for e: {Order.string(x, y) == EQ{} : Cmp}
  {x == y : String}

law order_string_flip:
  for x: String
  for y: String
  {Order.string(y, x) == flip(Order.string(x, y)) : Cmp}

law order_string_trans:
  for x: String
  for y: String
  for z: String
  for e1: {Order.string(x, y) == LT{} : Cmp}
  for e2: {Order.string(y, z) == LT{} : Cmp}
  {Order.string(x, z) == LT{} : Cmp}

# Lower code points first, and a prefix before its extensions.
law order_string_fixtures:
  {[Order.string("a", "b"), Order.string("ab", "a"), Order.string("", "a"), Order.string("é", "z")]
   == [LT{}, GT{}, LT{}, GT{}] : List<&2, Cmp>}

# Ghost weight from tree shape: weight = stored size + 1, so OTip has weight 1 and
# OBin{lo, hi} has weight w(lo) + w(hi). Balance is Hirai-Yamamoto (delta 3, gamma 2).
def omap_weight(-K: Data, -V: Data, m: O.OMap<K, V>) -> Nat:
  match m:
    case O.OTip{}:
      1n
    case O.OBin{s, k, v, lo, hi}:
      Nat.add(omap_weight(K, V, lo), omap_weight(K, V, hi))

# A caller constructing OBin directly must supply real cache evidence.
type OCacheParts<-Root: Data, -Lo: Data, -Hi: Data> is Data:
  OCacheParts{root: Root, lo: Lo, hi: Hi}

def omap_cached(-K: Data, -V: Data, m: O.OMap<K, V>) -> Data:
  match m:
    case O.OTip{}:
      Unit
    case O.OBin{s, k, v, +lo, +hi}:
      OCacheParts<{1n+U32.to_nat(s) == Nat.add(omap_weight(K, V, lo), omap_weight(K, V, hi)) : Nat},
        omap_cached(K, V, lo), omap_cached(K, V, hi)>

def weight_ok(+wl: Nat, +wh: Nat) -> Bool:
  Nat.is_le(wh, Nat.mul(3n, wl)) && Nat.is_le(wl, Nat.mul(3n, wh))

def weight_balanced(-K: Data, -V: Data, m: O.OMap<K, V>) -> Bool:
  match m:
    case O.OTip{}:
      True{}
    case O.OBin{s, k, v, +lo, +hi}:
      weight_ok(omap_weight(K, V, lo), omap_weight(K, V, hi))
        && weight_balanced(K, V, lo) && weight_balanced(K, V, hi)

# The ghost map builds the same nodes and rotations with Nat comparisons.
# The bridge laws require accurate cached sizes and a bound that rules out
# overflow in the largest intermediate weight comparison.
def g_heavy_hi(-K: Data, -V: Data, +lo: O.OMap<K, V>, +hi: O.OMap<K, V>) -> Bool:
  Nat.is_gt(omap_weight(K, V, hi), Nat.mul(3n, omap_weight(K, V, lo)))

def g_heavy_lo(-K: Data, -V: Data, +lo: O.OMap<K, V>, +hi: O.OMap<K, V>) -> Bool:
  Nat.is_gt(omap_weight(K, V, lo), Nat.mul(3n, omap_weight(K, V, hi)))

def g_rot_lo(-K: Data, -V: Data, k: K, v: V, lo: O.OMap<K, V>, hi: O.OMap<K, V>) -> O.OMap<K, V>:
  match hi:
    case O.OTip{}:
      O.OMap.bin(K, V, k, v, lo, O.OTip{})
    case O.OBin{s, hk, hv, +hl, +hh}:
      O.OMap.rot_lo.pick(K, V,
        Nat.is_lt(omap_weight(K, V, hl), Nat.mul(2n, omap_weight(K, V, hh))),
        k, v, lo, hk, hv, hl, hh)

def g_rot_hi(-K: Data, -V: Data, k: K, v: V, lo: O.OMap<K, V>, hi: O.OMap<K, V>) -> O.OMap<K, V>:
  match lo:
    case O.OTip{}:
      O.OMap.bin(K, V, k, v, O.OTip{}, hi)
    case O.OBin{s, lk, lv, +ll, +lh}:
      O.OMap.rot_hi.pick(K, V,
        Nat.is_lt(omap_weight(K, V, lh), Nat.mul(2n, omap_weight(K, V, ll))),
        k, v, lk, lv, ll, lh, hi)

def g_balance.if(
  -K: Data, -V: Data, heavy_hi: Bool, heavy_lo: Bool, k: K, v: V,
  lo: O.OMap<K, V>, hi: O.OMap<K, V>
) -> O.OMap<K, V>:
  match heavy_hi heavy_lo:
    case True{} _:
      g_rot_lo(K, V, k, v, lo, hi)
    case False{} True{}:
      g_rot_hi(K, V, k, v, lo, hi)
    case False{} False{}:
      O.OMap.bin(K, V, k, v, lo, hi)

def g_balance(-K: Data, -V: Data, k: K, v: V, +lo: O.OMap<K, V>, +hi: O.OMap<K, V>) -> O.OMap<K, V>:
  g_balance.if(K, V, g_heavy_hi(K, V, lo, hi), g_heavy_lo(K, V, lo, hi), k, v, lo, hi)

def g_put(
  ~K: Data, ~V: Data, ~cmp: K -> K -> Cmp, m: O.OMap<K, V>, +k: K, +v: V
) -> O.OMap<K, V>:
  match m:
    case O.OTip{}:
      O.OBin{1, k, v, O.OTip{}, O.OTip{}}
    case O.OBin{+s, +key, +val, +lo, +hi}:
      O.Cmp.case(O.OMap<K, V>, cmp(k, key),
        u => g_balance(K, V, key, val, g_put(~K, ~V, ~cmp, lo, k, v), hi),
        u => O.OBin{s, key, v, lo, hi},
        u => g_balance(K, V, key, val, lo, g_put(~K, ~V, ~cmp, hi, k, v)))

def g_pop_min.fin(
  -K: Data, -V: Data, k: K, v: V, hi: O.OMap<K, V>, r: K & V & O.OMap<K, V>
) -> K & V & O.OMap<K, V>:
  (mk, mv, lo) = r
  (mk, mv, g_balance(K, V, k, v, lo, hi))

def g_pop_min(
  -K: Data, -V: Data, lo: O.OMap<K, V>, k: K, v: V, hi: O.OMap<K, V>
) -> K & V & O.OMap<K, V>:
  match lo:
    case O.OTip{}:
      (k, v, hi)
    case O.OBin{s, lk, lv, ll, lh}:
      g_pop_min.fin(K, V, k, v, hi, g_pop_min(K, V, ll, lk, lv, lh))

def g_glue.fin(-K: Data, -V: Data, lo: O.OMap<K, V>, r: K & V & O.OMap<K, V>) -> O.OMap<K, V>:
  (k, v, hi) = r
  g_balance(K, V, k, v, lo, hi)

def g_glue(-K: Data, -V: Data, lo: O.OMap<K, V>, hi: O.OMap<K, V>) -> O.OMap<K, V>:
  match hi:
    case O.OTip{}:
      lo
    case O.OBin{s, k, v, hl, hh}:
      g_glue.fin(K, V, lo, g_pop_min(K, V, hl, k, v, hh))

def g_del(
  ~K: Data, ~V: Data, ~cmp: K -> K -> Cmp, m: O.OMap<K, V>, +k: K
) -> O.OMap<K, V>:
  match m:
    case O.OTip{}:
      O.OTip{}
    case O.OBin{+s, +key, +val, +lo, +hi}:
      O.Cmp.case(O.OMap<K, V>, cmp(k, key),
        u => g_balance(K, V, key, val, g_del(~K, ~V, ~cmp, lo, k), hi),
        u => g_glue(K, V, lo, hi),
        u => g_balance(K, V, key, val, lo, g_del(~K, ~V, ~cmp, hi, k)))

def omap_growth(present: Bool, n: Nat) -> Nat:
  Nat.add(Bool.pick(Nat, present, 0n, 1n), n)

law omap_g_put_matches:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for +k: K
  for +v: V
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, 1n+omap_weight(K, V, m)), limit) == True{} : Bool}
  {O.OMap.put(~K, ~V, ~cmp, m, k, v) == g_put(~K, ~V, ~cmp, m, k, v) : O.OMap<K, V>}

law omap_put_size:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for +k: K
  for +v: V
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for +cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, 1n+omap_weight(K, V, m)), limit) == True{} : Bool}
  {U32.to_nat(O.OMap.size(K, V, O.OMap.put(~K, ~V, ~cmp, m, k, v)))
    == omap_growth(O.OMap.has(~K, ~V, ~cmp, m, k), U32.to_nat(O.OMap.size(K, V, m))) : Nat}

def omap_loss(present: Bool) -> Nat:
  Bool.pick(Nat, present, 1n, 0n)

law omap_g_del_matches:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for +k: K
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, omap_weight(K, V, m)), limit) == True{} : Bool}
  {O.OMap.del(~K, ~V, ~cmp, m, k) == g_del(~K, ~V, ~cmp, m, k) : O.OMap<K, V>}

law omap_del_size_exact:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for +k: K
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for +cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, omap_weight(K, V, m)), limit) == True{} : Bool}
  {Nat.add(omap_loss(O.OMap.has(~K, ~V, ~cmp, m, k)), U32.to_nat(O.OMap.size(K, V, O.OMap.del(~K, ~V, ~cmp, m, k))))
    == U32.to_nat(O.OMap.size(K, V, m)) : Nat}

law omap_put_weight_balanced:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for wb: {weight_balanced(K, V, m) == True{} : Bool}
  for +k: K
  for +v: V
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, 1n+omap_weight(K, V, m)), limit) == True{} : Bool}
  {weight_balanced(K, V, O.OMap.put(~K, ~V, ~cmp, m, k, v)) == True{} : Bool}

law omap_del_weight_balanced:
  for ~K: Data
  for ~V: Data
  for ~cmp: K -> K -> Cmp
  for +m: O.OMap<K, V>
  for wb: {weight_balanced(K, V, m) == True{} : Bool}
  for +k: K
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  for cache: omap_cached(K, V, m)
  for fit: {Nat.is_lt(Nat.mul(3n, omap_weight(K, V, m)), limit) == True{} : Bool}
  {weight_balanced(K, V, O.OMap.del(~K, ~V, ~cmp, m, k)) == True{} : Bool}


def vec_model_set(-T: Data, n: Nat, seed: T, +xs: List<&2, T>, +i: Nat, v: T) -> List<&2, T>:
  Bool.pick(List<&2, T>, Nat.is_lt(i, n), VecList.write(T, seed, i, xs, v), xs)

def vec_model_get(-T: Data, n: Nat, seed: T, xs: List<&2, T>, +i: Nat) -> Maybe<&2, T>:
  Bool.pick(Maybe<&2, T>, Nat.is_lt(i, n), Some{VecList.at(T, seed, xs, i)}, None{})

# Backed vectors have a perfect array with a representable size. The same
# model covers spare capacity, updates at any index, and reads past the end.
law vec_get_after_set:
  for ~T: Data
  for +d: Nat
  for +seed: T
  for +xs: List<&2, T>
  for +n: U32
  for +i: U32
  for +j: U32
  for +v: T
  for +depth: NatProof.lt(d, 32n)
  for +len: NatProof.le(U32.to_nat(n), Lemmas.pow2(d))
  {V.Vec.get(~T, V.Vec.set(~T, V.Vec{n, VecList.build(T, d, seed, xs)}, i, v), j)
    == (V.Vec{n, VecList.build(T, d, seed, vec_model_set(T, U32.to_nat(n), seed, xs, U32.to_nat(i), v))},
      vec_model_get(T, U32.to_nat(n), seed, vec_model_set(T, U32.to_nat(n), seed, xs, U32.to_nat(i), v), U32.to_nat(j)))
    : V.Vec<T> & Maybe<&2, T>}

def deque_front(-A: Data, before: List<&2, A>, m: Maybe<&1, A & D.Deque<&2, A>>) -> Data:
  match m:
    case None{}:
      {before == Nil{} : List<&2, A>}
    case Some{(x, d)}:
      {before == Con{x, D.Deque.to_list(&2, A, d)} : List<&2, A>}

def deque_back(-A: Data, before: List<&2, A>, m: Maybe<&1, A & D.Deque<&2, A>>) -> Data:
  match m:
    case None{}:
      {before == Nil{} : List<&2, A>}
    case Some{(x, d)}:
      {before == List.append(&2, A, D.Deque.to_list(&2, A, d), [x]) : List<&2, A>}

law deque_pop_front_model:
  for -A: Data
  for +d: D.Deque<&2, A>
  deque_front(A, D.Deque.to_list(&2, A, d), D.Deque.pop_front(&2, A, d))

law deque_pop_back_model:
  for -A: Data
  for +d: D.Deque<&2, A>
  deque_back(A, D.Deque.to_list(&2, A, d), D.Deque.pop_back(&2, A, d))

def list_mass(~A: Data, ~w: A -> Nat, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, t}:
      Nat.add(w(x), list_mass(~A, ~w, t))

# Arbitrary weights include the one-or-zero occurrence test for each value.
law heap_sort:
  for ~A: Data
  for ~le: A -> A -> Bool
  for ~trans: HeapOrder.Trans(~A, ~le)
  for ~total: HeapOrder.Total(~A, ~le)
  for ~w: A -> Nat
  for +xs: List<&2, A>
  HeapInv.Both<HeapOrder.sorted(~A, ~le, H.Heap.sort(~A, ~le, xs)),
    {list_mass(~A, ~w, H.Heap.sort(~A, ~le, xs)) == list_mass(~A, ~w, xs) : Nat}>

def hkey(k: U32) -> U32:
  (k .&. 1 : U32)

def hm() -> M.HMap<U32, U32>:
  m = M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, M.HMap.new(U32, U32), 2, 20)
  M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, m, 3, 30)

law hmap_get_put:
  {M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq,
     M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 4, 40), 4)
   == Some{40} : Maybe<&2, U32>}

law hmap_get_put_other:
  {M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq,
     M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 4, 40), 3)
   == M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 3) : Maybe<&2, U32>}

law hmap_collision:
  {M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq,
     M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 4, 40), 2)
   == Some{20} : Maybe<&2, U32>}

law hmap_replace_collision:
  {M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq,
     M.HMap.put(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 2, 22), 2)
   == Some{22} : Maybe<&2, U32>}

def full(k: U32) -> U32:
  k

law hmap_high_bit:
  {M.HMap.get(~U32, ~U32, ~full, ~U32.is_eq,
     M.HMap.put(~U32, ~U32, ~full, ~U32.is_eq,
       M.HMap.put(~U32, ~U32, ~full, ~U32.is_eq, M.HMap.new(U32, U32), 0, 10),
       2147483648, 20), 0)
   == Some{10} : Maybe<&2, U32>}

law hmap_missing_collision:
  {M.HMap.get(~U32, ~U32, ~hkey, ~U32.is_eq, hm(), 4)
   == None{} : Maybe<&2, U32>}

# The HMap laws below hold for every eq that is reflexive (eq(x, x) is True)
# and sound (eq(x, y) is True only when x == y), as each law states. Equal keys
# then hash alike because hash is a function, so the hash needs no assumption.
# They hold for well-formed maps: hmap_wf, which HMap.new, put and del keep.

# No entry of xs has a key equal to k.
def hmap_absent(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool, xs: List<&2, M.Entry<K, V>>, +k: K
) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{M.Entry{+key, val}, rest}:
      Bool.not(eq(k, key)) && hmap_absent(~K, ~V, ~eq, rest, k)

# No two entries of xs have equal keys.
def hmap_distinct(~K: Data, ~V: Data, ~eq: K -> K -> Bool, xs: List<&2, M.Entry<K, V>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{M.Entry{+key, val}, +rest}:
      hmap_absent(~K, ~V, ~eq, rest, key) && hmap_distinct(~K, ~V, ~eq, rest)

# Every key of xs hashes to h.
def hmap_hashed(
  ~K: Data, ~V: Data, ~hash: K -> U32, xs: List<&2, M.Entry<K, V>>, +h: U32
) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{M.Entry{key, val}, rest}:
      U32.is_eq(h, hash(key)) && hmap_hashed(~K, ~V, ~hash, rest, h)

# A trie with n levels left: buckets hold distinct keys; above the last level,
# a bucket's keys hash to its hash; the last level has no branches.
def hmap_wf.go(
  ~K: Data, ~V: Data, ~hash: K -> U32, ~eq: K -> K -> Bool, +n: Nat, m: M.HMap<K, V>
) -> Bool:
  match n:
    case 0n:
      match m:
        case M.HNil{}:
          True{}
        case M.HLeaf{h, es}:
          hmap_distinct(~K, ~V, ~eq, es)
        case M.HBranch{lo, hi}:
          False{}
    case 1n+p:
      match m:
        case M.HNil{}:
          True{}
        case M.HLeaf{h, +es}:
          hmap_hashed(~K, ~V, ~hash, es, h) && hmap_distinct(~K, ~V, ~eq, es)
        case M.HBranch{lo, hi}:
          hmap_wf.go(~K, ~V, ~hash, ~eq, p, lo) && hmap_wf.go(~K, ~V, ~hash, ~eq, p, hi)

def hmap_wf(~K: Data, ~V: Data, ~hash: K -> U32, ~eq: K -> K -> Bool, m: M.HMap<K, V>) -> Bool:
  hmap_wf.go(~K, ~V, ~hash, ~eq, 32n, m)

law hmap_put_wf:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~refl: @x: K -> {eq(x, x) == True{} : Bool}
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k: K
  for +v: V
  {hmap_wf(~K, ~V, ~hash, ~eq, M.HMap.put(~K, ~V, ~hash, ~eq, m, k, v)) == True{} : Bool}

law hmap_del_wf:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k: K
  {hmap_wf(~K, ~V, ~hash, ~eq, M.HMap.del(~K, ~V, ~hash, ~eq, m, k)) == True{} : Bool}

law hmap_get_put_same:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~refl: @x: K -> {eq(x, x) == True{} : Bool}
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k: K
  for +v: V
  {M.HMap.get(~K, ~V, ~hash, ~eq, M.HMap.put(~K, ~V, ~hash, ~eq, m, k, v), k)
   == Some{v} : Maybe<&2, V>}

law hmap_get_put_other_key:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k2: K
  for +k: K
  for ne: {k2 != k : K}
  for +v: V
  {M.HMap.get(~K, ~V, ~hash, ~eq, M.HMap.put(~K, ~V, ~hash, ~eq, m, k2, v), k)
   == M.HMap.get(~K, ~V, ~hash, ~eq, m, k) : Maybe<&2, V>}

law hmap_get_del_same:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k: K
  {M.HMap.get(~K, ~V, ~hash, ~eq, M.HMap.del(~K, ~V, ~hash, ~eq, m, k), k)
   == None{} : Maybe<&2, V>}

law hmap_get_del_other_key:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for m: M.HMap<K, V>
  for +k2: K
  for +k: K
  for ne: {k2 != k : K}
  {M.HMap.get(~K, ~V, ~hash, ~eq, M.HMap.del(~K, ~V, ~hash, ~eq, m, k2), k)
   == M.HMap.get(~K, ~V, ~hash, ~eq, m, k) : Maybe<&2, V>}

law hmap_size_put_new:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for m: M.HMap<K, V>
  for wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k: K
  for +v: V
  for miss: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k) == None{} : Maybe<&2, V>}
  {M.HMap.size(K, V, M.HMap.put(~K, ~V, ~hash, ~eq, m, k, v))
   == 1n+M.HMap.size(K, V, m) : Nat}

law hmap_size_put_replace:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for m: M.HMap<K, V>
  for +k: K
  for +v: V
  for -w: V
  for hit: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k) == Some{w} : Maybe<&2, V>}
  {M.HMap.size(K, V, M.HMap.put(~K, ~V, ~hash, ~eq, m, k, v))
   == M.HMap.size(K, V, m) : Nat}

law hmap_size_del:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for m: M.HMap<K, V>
  for +k: K
  for -w: V
  for hit: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k) == Some{w} : Maybe<&2, V>}
  {1n+M.HMap.size(K, V, M.HMap.del(~K, ~V, ~hash, ~eq, m, k))
   == M.HMap.size(K, V, m) : Nat}

law hmap_size_del_missing:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for m: M.HMap<K, V>
  for +k: K
  for miss: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k) == None{} : Maybe<&2, V>}
  {M.HMap.size(K, V, M.HMap.del(~K, ~V, ~hash, ~eq, m, k))
   == M.HMap.size(K, V, m) : Nat}

# Two distinct keys with one hash share a bucket; both stay reachable.
law hmap_collision_get:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~refl: @x: K -> {eq(x, x) == True{} : Bool}
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for +m: M.HMap<K, V>
  for +wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k1: K
  for +k2: K
  for ne: {k2 != k1 : K}
  for same: {hash(k1) == hash(k2) : U32}
  for +v1: V
  for +v2: V
  {M.HMap.get(~K, ~V, ~hash, ~eq,
     M.HMap.put(~K, ~V, ~hash, ~eq, M.HMap.put(~K, ~V, ~hash, ~eq, m, k1, v1), k2, v2), k1)
   == Some{v1} : Maybe<&2, V>}

law hmap_collision_size:
  for ~K: Data
  for ~V: Data
  for ~hash: K -> U32
  for ~eq: K -> K -> Bool
  for ~refl: @x: K -> {eq(x, x) == True{} : Bool}
  for ~sound: @x: K -> @y: K -> {eq(x, y) == True{} : Bool} -> {x == y : K}
  for +m: M.HMap<K, V>
  for +wf: {hmap_wf(~K, ~V, ~hash, ~eq, m) == True{} : Bool}
  for +k1: K
  for +k2: K
  for ne: {k1 != k2 : K}
  for same: {hash(k1) == hash(k2) : U32}
  for +v1: V
  for +v2: V
  for miss1: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k1) == None{} : Maybe<&2, V>}
  for miss2: {M.HMap.get(~K, ~V, ~hash, ~eq, m, k2) == None{} : Maybe<&2, V>}
  {M.HMap.size(K, V,
     M.HMap.put(~K, ~V, ~hash, ~eq, M.HMap.put(~K, ~V, ~hash, ~eq, m, k1, v1), k2, v2))
   == 2n+M.HMap.size(K, V, m) : Nat}

# A trace lists its newest operation first. Some pushes and None pops.
law aheap_trace:
  for ~T: Data
  for ~le: T -> T -> Bool
  for ~trans: HeapOrder.Trans(~T, ~le)
  for ~total: HeapOrder.Total(~T, ~le)
  for ~w: T -> Nat
  for +ops: List<&2, Maybe<&2, T>>
  for fits: History.Fits(T, ops)
  History.Invariant(~T, ~le, ~w, History.run(~T, ~le, ~w, ops), History.count(T, ops), History.pushed(~T, ~w, ops))

def aheap_output(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, r: List<&2, T> & Nat, input: Nat) -> Data:
  (+xs, out) = r
  HeapInv.Both<HeapOrder.sorted(~T, ~le, xs), {Nat.add(out, list_mass(~T, ~w, xs)) == input : Nat}>

# The drain is sorted. Its weight plus the earlier pops equals the weight of all pushes.
law aheap_drain:
  for ~T: Data
  for ~le: T -> T -> Bool
  for ~trans: HeapOrder.Trans(~T, ~le)
  for ~total: HeapOrder.Total(~T, ~le)
  for ~w: T -> Nat
  for +ops: List<&2, Maybe<&2, T>>
  for fits: History.Fits(T, ops)
  aheap_output(~T, ~le, ~w, History.finish(~T, ~le, History.run(~T, ~le, ~w, ops)), History.pushed(~T, ~w, ops))
