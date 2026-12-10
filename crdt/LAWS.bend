import Base
import bend-kit-cbor@0.3.0.3/cbor.bend as Cbor
import ./crdt.bend as Crdt
import ../lemmas/lemmas.bend as Lemmas

def count_at(m: Maybe<&2, List<&2, U32>>, j: Nat) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      Some{U32.to_nat(Crdt.GCounter.get(s, j))}

def checked(fits: Bool, n: Nat) -> Maybe<&2, Nat>:
  match fits:
    case True{}:
      Some{n}
    case False{}:
      None{}

def inc_expected(+changed: U32, +queried: U32, same: Bool, +limit: Nat) -> Maybe<&2, Nat>:
  checked(Nat.is_lt(1n+U32.to_nat(changed), limit),
    Bool.pick(Nat, same, 1n+U32.to_nat(queried), U32.to_nat(queried)))

# No result exactly at overflow. Otherwise every lookup observes one increment
# at i or the original count at j, including for absent replica IDs.
law inc_lookup:
  for +s: List<&2, U32>
  for +i: Nat
  for +j: Nat
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {count_at(Crdt.GCounter.inc(s, i), j)
    == inc_expected(Crdt.GCounter.get(s, i), Crdt.GCounter.get(s, j), Nat.is_eq(i, j), limit) : Maybe<&2, Nat>}

def value_nat(m: Maybe<&2, U32>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{n}:
      Some{U32.to_nat(n)}

def sum_expected(+sum: Nat, +limit: Nat) -> Maybe<&2, Nat>:
  checked(Nat.is_lt(sum, limit), sum)

# The bounded value is exactly the unbounded sum, or None when it cannot fit.
law value_exact:
  for +s: List<&2, U32>
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {value_nat(Crdt.GCounter.value(s)) == sum_expected(Crdt.GCounter.value_exact(s), limit) : Maybe<&2, Nat>}

def pn_seen(negative: Bool, m: Maybe<&2, Crdt.PNCounter>, j: Nat) -> Maybe<&1, Nat & List<&2, U32>>:
  match negative m:
    case _ None{}:
      None{}
    case False{} Some{Crdt.PN{p, n}}:
      Some{(U32.to_nat(Crdt.GCounter.get(p, j)), n)}
    case True{} Some{Crdt.PN{p, n}}:
      Some{(U32.to_nat(Crdt.GCounter.get(n, j)), p)}

def pn_expected(count: Maybe<&2, Nat>, other: List<&2, U32>) -> Maybe<&1, Nat & List<&2, U32>>:
  match count:
    case None{}:
      None{}
    case Some{v}:
      Some{(v, other)}

# The modified half behaves like a GCounter; the other half is unchanged.
law pn_inc_lookup:
  for +p: List<&2, U32>
  for +n: List<&2, U32>
  for +i: Nat
  for +j: Nat
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {pn_seen(False{}, Crdt.PNCounter.inc(Crdt.PN{p, n}, i), j)
    == pn_expected(inc_expected(Crdt.GCounter.get(p, i), Crdt.GCounter.get(p, j), Nat.is_eq(i, j), limit), n)
    : Maybe<&1, Nat & List<&2, U32>>}

law pn_dec_lookup:
  for +p: List<&2, U32>
  for +n: List<&2, U32>
  for +i: Nat
  for +j: Nat
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {pn_seen(True{}, Crdt.PNCounter.dec(Crdt.PN{p, n}, i), j)
    == pn_expected(inc_expected(Crdt.GCounter.get(n, i), Crdt.GCounter.get(n, j), Nat.is_eq(i, j), limit), p)
    : Maybe<&1, Nat & List<&2, U32>>}

def pn_value_nat(m: Maybe<&1, Bool & U32>) -> Maybe<&1, Bool & Nat>:
  match m:
    case None{}:
      None{}
    case Some{(sign, magnitude)}:
      Some{(sign, U32.to_nat(magnitude))}

def pn_sum(p: Maybe<&2, Nat>, n: Maybe<&2, Nat>) -> Maybe<&1, Bool & Nat>:
  match p n:
    case Some{+a} Some{+b}:
      Some{Crdt.PNCounter.value_exact.diff(Nat.is_lt(a, b), a, b)}
    case _ _:
      None{}

# A PN value preserves the sign and magnitude of the exact difference,
# but only when both halves fit independently.
law pn_value_exact:
  for +p: List<&2, U32>
  for +n: List<&2, U32>
  for +limit: Nat
  for +width: {Lemmas.pow2(32n) == limit : Nat}
  {pn_value_nat(Crdt.PNCounter.value(Crdt.PN{p, n}))
    == pn_sum(sum_expected(Crdt.GCounter.value_exact(p), limit), sum_expected(Crdt.GCounter.value_exact(n), limit))
    : Maybe<&1, Bool & Nat>}

law k_value_exact:
  for -K: Data
  for +s: Crdt.KCounter<K>
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {value_nat(Crdt.KCounter.value(K, s)) == sum_expected(Crdt.KCounter.value_exact(K, s), limit) : Maybe<&2, Nat>}

def k_count_at(~K: Data, ~cmp: K -> K -> Cmp, m: Maybe<&2, Crdt.KCounter<K>>, j: K) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      Some{U32.to_nat(Crdt.KCounter.get(~K, ~cmp, s, j))}

# A valid sparse counter has one count per key. Its lookup obeys the same
# increment and overflow rule as the dense counter.
law k_inc_lookup:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~trans: @x: K -> @y: K -> @z: K -> {Cmp.is_lt(cmp(x, y)) == True{} : Bool} -> {Cmp.is_lt(cmp(y, z)) == True{} : Bool} -> {Cmp.is_lt(cmp(x, z)) == True{} : Bool}
  for +s: Crdt.KCounter<K>
  for +k: K
  for +j: K
  for valid: {Crdt.KCounter.valid(~K, ~cmp, s) == True{} : Bool}
  for +limit: Nat
  for width: {Lemmas.pow2(32n) == limit : Nat}
  {k_count_at(~K, ~cmp, Crdt.KCounter.inc(~K, ~cmp, s, k), j) ==
    inc_expected(Crdt.KCounter.get(~K, ~cmp, s, k), Crdt.KCounter.get(~K, ~cmp, s, j), Cmp.is_eq(cmp(j, k)), limit) : Maybe<&2, Nat>}

# True when m is None or holds a valid state.
def ok_valid(m: Maybe<&2, List<&2, U32>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{s}:
      Crdt.GCounter.valid(s)

# Equality of two states as lists.
def same(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Nil{} Con{y, ys}:
      False{}
    case Con{x, xs} Nil{}:
      False{}
    case Con{x, xs} Con{y, ys}:
      Bool.and(U32.is_eq(x, y), same(xs, ys))

def member(+x: List<&2, U32>, ys: List<&2, List<&2, U32>>) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, t}:
      Bool.or(same(x, y), member(x, t))

# True when every state in xs is also in ys.
def covers(xs: List<&2, List<&2, U32>>, +ys: List<&2, List<&2, U32>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(member(x, ys), covers(t, ys))

# Merge is a join: commutative, associative, and idempotent.
law merge_comm:
  for a: List<&2, U32>
  for b: List<&2, U32>
  {Crdt.GCounter.merge(a, b) == Crdt.GCounter.merge(b, a) : List<&2, U32>}

law merge_assoc:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for c: List<&2, U32>
  {Crdt.GCounter.merge(Crdt.GCounter.merge(a, b), c)
   == Crdt.GCounter.merge(a, Crdt.GCounter.merge(b, c)) : List<&2, U32>}

# Merge is a least upper bound in the component-wise order.
law merge_upper_l:
  for a: List<&2, U32>
  for b: List<&2, U32>
  {Crdt.GCounter.le(a, Crdt.GCounter.merge(a, b)) == True{} : Bool}

law merge_upper_r:
  for a: List<&2, U32>
  for b: List<&2, U32>
  {Crdt.GCounter.le(b, Crdt.GCounter.merge(a, b)) == True{} : Bool}

law merge_least:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for c: List<&2, U32>
  for ha: {Crdt.GCounter.le(a, c) == True{} : Bool}
  for hb: {Crdt.GCounter.le(b, c) == True{} : Bool}
  {Crdt.GCounter.le(Crdt.GCounter.merge(a, b), c) == True{} : Bool}

# The component-wise order is a partial order on valid states.
law le_trans:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for c: List<&2, U32>
  for hab: {Crdt.GCounter.le(a, b) == True{} : Bool}
  for hbc: {Crdt.GCounter.le(b, c) == True{} : Bool}
  {Crdt.GCounter.le(a, c) == True{} : Bool}

law le_antisymm:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for va: {Crdt.GCounter.valid(a) == True{} : Bool}
  for vb: {Crdt.GCounter.valid(b) == True{} : Bool}
  for hab: {Crdt.GCounter.le(a, b) == True{} : Bool}
  for hba: {Crdt.GCounter.le(b, a) == True{} : Bool}
  {a == b : List<&2, U32>}

law merge_mono:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for c: List<&2, U32>
  for hab: {Crdt.GCounter.le(a, b) == True{} : Bool}
  {Crdt.GCounter.le(Crdt.GCounter.merge(a, c), Crdt.GCounter.merge(b, c)) == True{} : Bool}

# Merge and increment keep a state valid.
law merge_valid:
  for a: List<&2, U32>
  for b: List<&2, U32>
  for ha: {Crdt.GCounter.valid(a) == True{} : Bool}
  for hb: {Crdt.GCounter.valid(b) == True{} : Bool}
  {Crdt.GCounter.valid(Crdt.GCounter.merge(a, b)) == True{} : Bool}

law inc_valid:
  for +s: List<&2, U32>
  for +i: Nat
  for +t: List<&2, U32>
  for h: {Crdt.GCounter.valid(s) == True{} : Bool}
  for ok: {Crdt.GCounter.inc(s, i) == Some{t} : Maybe<&2, List<&2, U32>>}
  {Crdt.GCounter.valid(t) == True{} : Bool}

# Two replicas that received the same states, in any order and with any
# duplicates, hold the same state.
law converge:
  for xs: List<&2, List<&2, U32>>
  for ys: List<&2, List<&2, U32>>
  for hx: {covers(xs, ys) == True{} : Bool}
  for hy: {covers(ys, xs) == True{} : Bool}
  {Crdt.GCounter.merge_all(xs) == Crdt.GCounter.merge_all(ys) : List<&2, U32>}

# The CBOR boundary admits only valid states.
law from_cbor_valid:
  for v: Cbor.Val
  for cap: U32
  {ok_valid(Crdt.GCounter.from_cbor(v, cap)) == True{} : Bool}

law cbor_roundtrip:
  for s: List<&2, U32>
  for cap: U32
  for hv: {Crdt.GCounter.valid(s) == True{} : Bool}
  for hc: {U32.is_le(Crdt.GCounter.size(s), cap) == True{} : Bool}
  {Crdt.GCounter.from_cbor(Crdt.GCounter.to_cbor(s), cap) == Some{s} : Maybe<&2, List<&2, U32>>}

law get_missing:
  {Crdt.GCounter.get([7], 3n) == 0 : U32}

def uint(n: U32) -> Cbor.Val:
  Cbor.UInt{Cbor.W64{0, n}}

law from_cbor_accepts:
  {Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0), uint(5)]}, 3)
   == Some{[3, 0, 5]} : Maybe<&2, List<&2, U32>>}

law from_cbor_trailing_zero:
  {Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0)]}, 8)
   == None{} : Maybe<&2, List<&2, U32>>}

law from_cbor_over_cap:
  {Crdt.GCounter.from_cbor(Cbor.Arr{[uint(3), uint(0), uint(5)]}, 2)
   == None{} : Maybe<&2, List<&2, U32>>}

law from_cbor_wide:
  {Crdt.GCounter.from_cbor(Cbor.Arr{[Cbor.UInt{Cbor.W64{1, 0}}]}, 8)
   == None{} : Maybe<&2, List<&2, U32>>}

law from_cbor_negative:
  {Crdt.GCounter.from_cbor(Cbor.Arr{[Cbor.NInt{Cbor.W64{0, 0}}]}, 8)
   == None{} : Maybe<&2, List<&2, U32>>}

law from_cbor_not_array:
  {Crdt.GCounter.from_cbor(uint(3), 8) == None{} : Maybe<&2, List<&2, U32>>}

def pn.parts(xs: List<&2, Crdt.PNCounter>, +negative: Bool) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Crdt.PN{p, n}, t}:
      Con{Bool.pick(List<&2, U32>, negative, n, p), pn.parts(t, negative)}

# Receiving the same PN states implies receiving the same states in each half.
def pn.covers(+xs: List<&2, Crdt.PNCounter>, +ys: List<&2, Crdt.PNCounter>) -> Bool:
  Bool.and(covers(pn.parts(xs, False{}), pn.parts(ys, False{})),
    covers(pn.parts(xs, True{}), pn.parts(ys, True{})))

def pn.ok_valid(m: Maybe<&2, Crdt.PNCounter>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{s}:
      Crdt.PNCounter.valid(s)

law pn_inc_valid:
  for +s: Crdt.PNCounter
  for +i: Nat
  for +t: Crdt.PNCounter
  for h: {Crdt.PNCounter.valid(s) == True{} : Bool}
  for ok: {Crdt.PNCounter.inc(s, i) == Some{t} : Maybe<&2, Crdt.PNCounter>}
  {Crdt.PNCounter.valid(t) == True{} : Bool}

law pn_dec_valid:
  for +s: Crdt.PNCounter
  for +i: Nat
  for +t: Crdt.PNCounter
  for h: {Crdt.PNCounter.valid(s) == True{} : Bool}
  for ok: {Crdt.PNCounter.dec(s, i) == Some{t} : Maybe<&2, Crdt.PNCounter>}
  {Crdt.PNCounter.valid(t) == True{} : Bool}

law pn_merge_valid:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for ha: {Crdt.PNCounter.valid(a) == True{} : Bool}
  for hb: {Crdt.PNCounter.valid(b) == True{} : Bool}
  {Crdt.PNCounter.valid(Crdt.PNCounter.merge(a, b)) == True{} : Bool}

law pn_from_cbor_valid:
  for v: Cbor.Val
  for cap: U32
  {pn.ok_valid(Crdt.PNCounter.from_cbor(v, cap)) == True{} : Bool}

law pn_cbor_roundtrip:
  for p: List<&2, U32>
  for n: List<&2, U32>
  for cap: U32
  for hv: {Crdt.PNCounter.valid(Crdt.PN{p, n}) == True{} : Bool}
  for hp: {U32.is_le(Crdt.GCounter.size(p), cap) == True{} : Bool}
  for hn: {U32.is_le(Crdt.GCounter.size(n), cap) == True{} : Bool}
  {Crdt.PNCounter.from_cbor(Crdt.PNCounter.to_cbor(Crdt.PN{p, n}), cap)
   == Some{Crdt.PN{p, n}} : Maybe<&2, Crdt.PNCounter>}

law pn_merge_comm:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  {Crdt.PNCounter.merge(a, b) == Crdt.PNCounter.merge(b, a) : Crdt.PNCounter}

law pn_merge_assoc:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for c: Crdt.PNCounter
  {Crdt.PNCounter.merge(Crdt.PNCounter.merge(a, b), c)
   == Crdt.PNCounter.merge(a, Crdt.PNCounter.merge(b, c)) : Crdt.PNCounter}

law pn_merge_idem:
  for a: Crdt.PNCounter
  {Crdt.PNCounter.merge(a, a) == a : Crdt.PNCounter}

law pn_merge_upper_l:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  {Crdt.PNCounter.le(a, Crdt.PNCounter.merge(a, b)) == True{} : Bool}

law pn_merge_upper_r:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  {Crdt.PNCounter.le(b, Crdt.PNCounter.merge(a, b)) == True{} : Bool}

law pn_merge_least:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for c: Crdt.PNCounter
  for ha: {Crdt.PNCounter.le(a, c) == True{} : Bool}
  for hb: {Crdt.PNCounter.le(b, c) == True{} : Bool}
  {Crdt.PNCounter.le(Crdt.PNCounter.merge(a, b), c) == True{} : Bool}

law pn_le_refl:
  for a: Crdt.PNCounter
  {Crdt.PNCounter.le(a, a) == True{} : Bool}

law pn_le_trans:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for c: Crdt.PNCounter
  for hab: {Crdt.PNCounter.le(a, b) == True{} : Bool}
  for hbc: {Crdt.PNCounter.le(b, c) == True{} : Bool}
  {Crdt.PNCounter.le(a, c) == True{} : Bool}

law pn_le_antisymm:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for va: {Crdt.PNCounter.valid(a) == True{} : Bool}
  for vb: {Crdt.PNCounter.valid(b) == True{} : Bool}
  for hab: {Crdt.PNCounter.le(a, b) == True{} : Bool}
  for hba: {Crdt.PNCounter.le(b, a) == True{} : Bool}
  {a == b : Crdt.PNCounter}

law pn_merge_mono:
  for a: Crdt.PNCounter
  for b: Crdt.PNCounter
  for c: Crdt.PNCounter
  for hab: {Crdt.PNCounter.le(a, b) == True{} : Bool}
  {Crdt.PNCounter.le(Crdt.PNCounter.merge(a, c), Crdt.PNCounter.merge(b, c)) == True{} : Bool}

law pn_converge:
  for xs: List<&2, Crdt.PNCounter>
  for ys: List<&2, Crdt.PNCounter>
  for hx: {pn.covers(xs, ys) == True{} : Bool}
  for hy: {pn.covers(ys, xs) == True{} : Bool}
  {Crdt.PNCounter.merge_all(xs) == Crdt.PNCounter.merge_all(ys) : Crdt.PNCounter}

law pn_from_cbor_trailing_zero:
  {Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[uint(0)]}, Cbor.Arr{[]}]}, 8)
   == None{} : Maybe<&2, Crdt.PNCounter>}

law pn_from_cbor_negative:
  {Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[]}, Cbor.Arr{[Cbor.NInt{Cbor.W64{0, 0}}]}]}, 8)
   == None{} : Maybe<&2, Crdt.PNCounter>}

law pn_from_cbor_over_cap:
  {Crdt.PNCounter.from_cbor(Cbor.Arr{[Cbor.Arr{[]}, Cbor.Arr{[uint(1), uint(1)]}]}, 1)
   == None{} : Maybe<&2, Crdt.PNCounter>}

# KCounter: a G-Counter keyed by sparse IDs. Two states are equal as counters
# when get agrees on every ID, so the join laws quantify over the ID k.
def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def k.grows(~K: Data, ~cmp: K -> K -> Cmp, +s: Crdt.KCounter<K>, m: Maybe<&2, Crdt.KCounter<K>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{t}:
      Crdt.KCounter.le(~K, ~cmp, s, t)

def k.ok_valid(~K: Data, ~cmp: K -> K -> Cmp, m: Maybe<&2, Crdt.KCounter<K>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{s}:
      Crdt.KCounter.valid(~K, ~cmp, s)

# Equality of two states entry by entry, with IDs compared by cmp.
def k.same(~K: Data, ~cmp: K -> K -> Cmp, a: Crdt.KCounter<K>, b: Crdt.KCounter<K>) -> Bool:
  match a b:
    case Crdt.KNil{} Crdt.KNil{}:
      True{}
    case Crdt.KNil{} Crdt.KCon{y, d, t}:
      False{}
    case Crdt.KCon{x, c, r} Crdt.KNil{}:
      False{}
    case Crdt.KCon{x, c, r} Crdt.KCon{y, d, t}:
      Bool.and(Bool.and(Cmp.is_eq(cmp(x, y)), U32.is_eq(c, d)), k.same(~K, ~cmp, r, t))

def k.member(~K: Data, ~cmp: K -> K -> Cmp, +x: Crdt.KCounter<K>, ys: List<&2, Crdt.KCounter<K>>) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, t}:
      Bool.or(k.same(~K, ~cmp, x, y), k.member(~K, ~cmp, x, t))

# True when every state in xs is also in ys.
def k.covers(~K: Data, ~cmp: K -> K -> Cmp, xs: List<&2, Crdt.KCounter<K>>, +ys: List<&2, Crdt.KCounter<K>>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(k.member(~K, ~cmp, x, ys), k.covers(~K, ~cmp, t, ys))

# Merge is a least upper bound in the order le.
law k_merge_upper_l:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  {Crdt.KCounter.le(~K, ~cmp, a, Crdt.KCounter.merge(~K, ~cmp, a, b)) == True{} : Bool}

law k_merge_upper_r:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  {Crdt.KCounter.le(~K, ~cmp, b, Crdt.KCounter.merge(~K, ~cmp, a, b)) == True{} : Bool}

law k_merge_least:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for c: Crdt.KCounter<K>
  for ha: {Crdt.KCounter.le(~K, ~cmp, a, c) == True{} : Bool}
  for hb: {Crdt.KCounter.le(~K, ~cmp, b, c) == True{} : Bool}
  {Crdt.KCounter.le(~K, ~cmp, Crdt.KCounter.merge(~K, ~cmp, a, b), c) == True{} : Bool}

law k_merge_valid:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for ha: {Crdt.KCounter.valid(~K, ~cmp, a) == True{} : Bool}
  for hb: {Crdt.KCounter.valid(~K, ~cmp, b) == True{} : Bool}
  {Crdt.KCounter.valid(~K, ~cmp, Crdt.KCounter.merge(~K, ~cmp, a, b)) == True{} : Bool}

law k_inc_valid:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for +s: Crdt.KCounter<K>
  for +k: K
  for +t: Crdt.KCounter<K>
  for h: {Crdt.KCounter.valid(~K, ~cmp, s) == True{} : Bool}
  for ok: {Crdt.KCounter.inc(~K, ~cmp, s, k) == Some{t} : Maybe<&2, Crdt.KCounter<K>>}
  {Crdt.KCounter.valid(~K, ~cmp, t) == True{} : Bool}

# Two replicas that received the same states, in any order and with any
# duplicates, hold the same counter.
law k_converge:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for xs: List<&2, Crdt.KCounter<K>>
  for ys: List<&2, Crdt.KCounter<K>>
  for hx: {k.covers(~K, ~cmp, xs, ys) == True{} : Bool}
  for hy: {k.covers(~K, ~cmp, ys, xs) == True{} : Bool}
  for +k: K
  {Crdt.KCounter.get(~K, ~cmp, Crdt.KCounter.merge_all(~K, ~cmp, xs), k)
   == Crdt.KCounter.get(~K, ~cmp, Crdt.KCounter.merge_all(~K, ~cmp, ys), k) : U32}

law k_from_cbor_valid:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~dec: Cbor.Val -> Maybe<&2, K>
  for v: Cbor.Val
  for cap: U32
  {k.ok_valid(~K, ~cmp, Crdt.KCounter.from_cbor(~K, ~cmp, ~dec, v, cap)) == True{} : Bool}

law k_cbor_roundtrip:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~enc: K -> Cbor.Val
  for ~dec: Cbor.Val -> Maybe<&2, K>
  for ~rt: @x: K -> {dec(enc(x)) == Some{x} : Maybe<&2, K>}
  for s: Crdt.KCounter<K>
  for cap: U32
  for hv: {Crdt.KCounter.valid(~K, ~cmp, s) == True{} : Bool}
  for hc: {U32.is_le(Crdt.KCounter.size(K, s), cap) == True{} : Bool}
  {Crdt.KCounter.from_cbor(~K, ~cmp, ~dec, Crdt.KCounter.to_cbor(~K, ~enc, s), cap)
   == Some{s} : Maybe<&2, Crdt.KCounter<K>>}

def kc(+id: U32, +n: U32, r: Crdt.KCounter<U32>) -> Crdt.KCounter<U32>:
  Crdt.KCon{id, n, r}

def k0() -> Crdt.KCounter<U32>:
  Crdt.KNil{}

law k_get_missing:
  {Crdt.KCounter.get(~U32, ~U32.cmp, kc(7, 2, k0()), 8) == 0 : U32}

def kv(+id: U32, +n: U32) -> Cbor.Val & Cbor.Val:
  (uint(id), uint(n))

def kdec(v: Cbor.Val) -> Maybe<&2, U32>:
  match v:
    case Cbor.UInt{w}:
      Cbor.W64{+hi, +lo} = w
      Bool.pick(Maybe<&2, U32>, U32.is_eq(hi, 0), Some{lo}, None{})
    case _:
      None{}

def kfrom(v: Cbor.Val, +cap: U32) -> Maybe<&2, Crdt.KCounter<U32>>:
  Crdt.KCounter.from_cbor(~U32, ~U32.cmp, ~kdec, v, cap)

law k_from_cbor_accepts:
  {kfrom(Cbor.Obj{[kv(3, 1), kv(900, 5)]}, 2) == Some{kc(3, 1, kc(900, 5, k0()))} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_unsorted:
  {kfrom(Cbor.Obj{[kv(900, 5), kv(3, 1)]}, 8) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_duplicate:
  {kfrom(Cbor.Obj{[kv(3, 1), kv(3, 2)]}, 8) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_zero:
  {kfrom(Cbor.Obj{[kv(3, 0)]}, 8) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_over_cap:
  {kfrom(Cbor.Obj{[kv(3, 1), kv(900, 5)]}, 1) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_bad_id:
  {kfrom(Cbor.Obj{[(Cbor.NInt{Cbor.W64{0, 0}}, uint(1))]}, 8) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_from_cbor_not_map:
  {kfrom(Cbor.Arr{[uint(3)]}, 8) == None{} : Maybe<&2, Crdt.KCounter<U32>>}

law k_le_refl:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for a: Crdt.KCounter<K>
  {Crdt.KCounter.le(~K, ~cmp, a, a) == True{} : Bool}

law k_le_trans:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for c: Crdt.KCounter<K>
  for hab: {Crdt.KCounter.le(~K, ~cmp, a, b) == True{} : Bool}
  for hbc: {Crdt.KCounter.le(~K, ~cmp, b, c) == True{} : Bool}
  {Crdt.KCounter.le(~K, ~cmp, a, c) == True{} : Bool}

law k_le_antisymm:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {Cmp.is_lt(cmp(x, y)) == True{} : Bool} -> {Cmp.is_lt(cmp(y, z)) == True{} : Bool} -> {Cmp.is_lt(cmp(x, z)) == True{} : Bool}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for va: {Crdt.KCounter.valid(~K, ~cmp, a) == True{} : Bool}
  for vb: {Crdt.KCounter.valid(~K, ~cmp, b) == True{} : Bool}
  for hab: {Crdt.KCounter.le(~K, ~cmp, a, b) == True{} : Bool}
  for hba: {Crdt.KCounter.le(~K, ~cmp, b, a) == True{} : Bool}
  {a == b : Crdt.KCounter<K>}

law k_merge_mono:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for c: Crdt.KCounter<K>
  for hab: {Crdt.KCounter.le(~K, ~cmp, a, b) == True{} : Bool}
  {Crdt.KCounter.le(~K, ~cmp, Crdt.KCounter.merge(~K, ~cmp, a, c), Crdt.KCounter.merge(~K, ~cmp, b, c)) == True{} : Bool}

law k_merge_comm_state:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {Cmp.is_lt(cmp(x, y)) == True{} : Bool} -> {Cmp.is_lt(cmp(y, z)) == True{} : Bool} -> {Cmp.is_lt(cmp(x, z)) == True{} : Bool}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for va: {Crdt.KCounter.valid(~K, ~cmp, a) == True{} : Bool}
  for vb: {Crdt.KCounter.valid(~K, ~cmp, b) == True{} : Bool}
  {Crdt.KCounter.merge(~K, ~cmp, a, b) == Crdt.KCounter.merge(~K, ~cmp, b, a) : Crdt.KCounter<K>}

law k_merge_assoc_state:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {Cmp.is_lt(cmp(x, y)) == True{} : Bool} -> {Cmp.is_lt(cmp(y, z)) == True{} : Bool} -> {Cmp.is_lt(cmp(x, z)) == True{} : Bool}
  for a: Crdt.KCounter<K>
  for b: Crdt.KCounter<K>
  for c: Crdt.KCounter<K>
  for va: {Crdt.KCounter.valid(~K, ~cmp, a) == True{} : Bool}
  for vb: {Crdt.KCounter.valid(~K, ~cmp, b) == True{} : Bool}
  for vc: {Crdt.KCounter.valid(~K, ~cmp, c) == True{} : Bool}
  {Crdt.KCounter.merge(~K, ~cmp, Crdt.KCounter.merge(~K, ~cmp, a, b), c)
   == Crdt.KCounter.merge(~K, ~cmp, a, Crdt.KCounter.merge(~K, ~cmp, b, c)) : Crdt.KCounter<K>}

law k_merge_idem_state:
  for ~K: Data
  for ~cmp: K -> K -> Cmp
  for ~refl: @x: K -> {cmp(x, x) == EQ{} : Cmp}
  for ~eq: @x: K -> @y: K -> {cmp(x, y) == EQ{} : Cmp} -> {x == y : K}
  for ~flip: @x: K -> @y: K -> {cmp(y, x) == flip(cmp(x, y)) : Cmp}
  for ~trans: @x: K -> @y: K -> @z: K -> {Cmp.is_lt(cmp(x, y)) == True{} : Bool} -> {Cmp.is_lt(cmp(y, z)) == True{} : Bool} -> {Cmp.is_lt(cmp(x, z)) == True{} : Bool}
  for a: Crdt.KCounter<K>
  for va: {Crdt.KCounter.valid(~K, ~cmp, a) == True{} : Bool}
  {Crdt.KCounter.merge(~K, ~cmp, a, a) == a : Crdt.KCounter<K>}
