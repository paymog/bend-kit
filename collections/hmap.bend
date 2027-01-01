# HMap: a hash trie keyed by any Data type, with equality-checked collision buckets.
# Equal keys must have equal hashes; different keys with one hash share a bucket.
import Base

type Entry<-K: Data, -V: Data> is Data:
  Entry{key: K, val: V}

type HMap<-K: Data, -V: Data> is Data:
  HNil{}
  HLeaf{hash: U32, entries: List<&2, Entry<K, V>>}
  HBranch{lo: HMap<K, V>, hi: HMap<K, V>}

def HMap.new(-K: Data, -V: Data) -> HMap<K, V>:
  HNil{}

# Case eliminator used by the trie proofs.
def HMap.bool(-A: Type, b: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match b:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def HMap.entries.head_eq(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  xs: List<&2, Entry<K, V>>, k: K
) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Entry{key, val}, rest}:
      eq(k, key)

def HMap.entries.get.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  xs: List<&2, Entry<K, V>>, hit: Bool, +k: K
) -> Maybe<&2, V>:
  match xs hit:
    case Nil{} _:
      None{}
    case Con{Entry{key, val}, rest} True{}:
      Some{val}
    case Con{Entry{key, val}, +rest} False{}:
      HMap.entries.get.go(~K, ~V, ~eq, rest, HMap.entries.head_eq(~K, ~V, ~eq, rest, k), k)

def HMap.entries.get(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  +xs: List<&2, Entry<K, V>>, +k: K
) -> Maybe<&2, V>:
  HMap.entries.get.go(~K, ~V, ~eq, xs, HMap.entries.head_eq(~K, ~V, ~eq, xs, k), k)

def HMap.entries.put.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  xs: List<&2, Entry<K, V>>, hit: Bool, +k: K, v: V
) -> List<&2, Entry<K, V>>:
  match xs hit:
    case Nil{} _:
      [Entry{k, v}]
    case Con{Entry{key, val}, rest} True{}:
      Entry{key, v} <> rest
    case Con{Entry{key, val}, +rest} False{}:
      Entry{key, val} <> HMap.entries.put.go(~K, ~V, ~eq, rest, HMap.entries.head_eq(~K, ~V, ~eq, rest, k), k, v)

def HMap.entries.put(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  +xs: List<&2, Entry<K, V>>, +k: K, v: V
) -> List<&2, Entry<K, V>>:
  HMap.entries.put.go(~K, ~V, ~eq, xs, HMap.entries.head_eq(~K, ~V, ~eq, xs, k), k, v)

def HMap.entries.del.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  xs: List<&2, Entry<K, V>>, hit: Bool, +k: K
) -> List<&2, Entry<K, V>>:
  match xs hit:
    case Nil{} _:
      Nil{}
    case Con{Entry{key, val}, rest} True{}:
      rest
    case Con{Entry{key, val}, +rest} False{}:
      Entry{key, val} <> HMap.entries.del.go(~K, ~V, ~eq, rest, HMap.entries.head_eq(~K, ~V, ~eq, rest, k), k)

def HMap.entries.del(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  +xs: List<&2, Entry<K, V>>, +k: K
) -> List<&2, Entry<K, V>>:
  HMap.entries.del.go(~K, ~V, ~eq, xs, HMap.entries.head_eq(~K, ~V, ~eq, xs, k), k)

def HMap.split.side(
  -K: Data, -V: Data, left: Bool, old: HMap<K, V>, fresh: HMap<K, V>
) -> HMap<K, V>:
  match left:
    case True{}:
      HBranch{old, fresh}
    case False{}:
      HBranch{fresh, old}

def HMap.low(hash: U32, mask: U32) -> Bool:
  U32.is_eq((hash .&. mask : U32), 0)

def HMap.same_bit(oldhash: U32, hash: U32, +mask: U32) -> Bool:
  U32.is_eq((oldhash .&. mask : U32), (hash .&. mask : U32))

def HMap.split.step(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, same: Bool, low: Bool, mask: U32, +oldhash: U32, entries: List<&2, Entry<K, V>>,
  +hash: U32, k: K, v: V
) -> HMap<K, V>:
  match n same:
    case 0n _:
      HLeaf{oldhash, HMap.entries.put(~K, ~V, ~eq, entries, k, v)}
    case 1n+p True{}:
      +next = (mask << 1n : U32)
      child = HMap.split.step(~K, ~V, ~eq, p, HMap.same_bit(oldhash, hash, next),
        HMap.low(oldhash, next), next, oldhash, entries, hash, k, v)
      HMap.split.side(K, V, low, child, HNil{})
    case 1n+p False{}:
      HMap.split.side(K, V, low, HLeaf{oldhash, entries}, HLeaf{hash, [Entry{k, v}]})

def HMap.split(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, +oldhash: U32, entries: List<&2, Entry<K, V>>, +hash: U32, k: K, v: V
) -> HMap<K, V>:
  HMap.split.step(~K, ~V, ~eq, n, HMap.same_bit(oldhash, hash, mask),
    HMap.low(oldhash, mask), mask, oldhash, entries, hash, k, v)

def HMap.put.leaf(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool, same: Bool,
  n: Nat, mask: U32, oldhash: U32, entries: List<&2, Entry<K, V>>, hash: U32, k: K, v: V
) -> HMap<K, V>:
  match same:
    case True{}:
      HLeaf{oldhash, HMap.entries.put(~K, ~V, ~eq, entries, k, v)}
    case False{}:
      HMap.split(~K, ~V, ~eq, n, mask, oldhash, entries, hash, k, v)

def HMap.put.step(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, low: Bool, +hash: U32, k: K, v: V
) -> HMap<K, V>:
  match n:
    case 0n:
      match m:
        case HNil{}:
          HLeaf{hash, [Entry{k, v}]}
        case HLeaf{oldhash, entries}:
          HLeaf{oldhash, HMap.entries.put(~K, ~V, ~eq, entries, k, v)}
        case HBranch{lo, hi}:
          HBranch{lo, hi}
    case 1n+p:
      match m low:
        case HNil{} _:
          HLeaf{hash, [Entry{k, v}]}
        case HLeaf{+oldhash, entries} _:
          HMap.put.leaf(~K, ~V, ~eq, U32.is_eq(oldhash, hash), 1n+p, mask, oldhash, entries, hash, k, v)
        case HBranch{lo, hi} True{}:
          +next = (mask << 1n : U32)
          HBranch{HMap.put.step(~K, ~V, ~eq, p, next, lo, HMap.low(hash, next), hash, k, v), hi}
        case HBranch{lo, hi} False{}:
          +next = (mask << 1n : U32)
          HBranch{lo, HMap.put.step(~K, ~V, ~eq, p, next, hi, HMap.low(hash, next), hash, k, v)}

def HMap.put.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, +hash: U32, k: K, v: V
) -> HMap<K, V>:
  HMap.put.step(~K, ~V, ~eq, n, mask, m, HMap.low(hash, mask), hash, k, v)

def HMap.put(
  ~K: Data, ~V: Data, ~hash: K -> U32, ~eq: K -> K -> Bool,
  m: HMap<K, V>, +k: K, v: V
) -> HMap<K, V>:
  HMap.put.go(~K, ~V, ~eq, 32n, 1, m, hash(k), k, v)

def HMap.get.leaf(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  same: Bool, entries: List<&2, Entry<K, V>>, k: K
) -> Maybe<&2, V>:
  match same:
    case True{}:
      HMap.entries.get(~K, ~V, ~eq, entries, k)
    case False{}:
      None{}

def HMap.get.step(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, low: Bool, +hash: U32, k: K
) -> Maybe<&2, V>:
  match n:
    case 0n:
      match m:
        case HNil{}:
          None{}
        case HLeaf{oldhash, entries}:
          HMap.entries.get(~K, ~V, ~eq, entries, k)
        case HBranch{lo, hi}:
          None{}
    case 1n+p:
      match m low:
        case HNil{} _:
          None{}
        case HLeaf{oldhash, entries} _:
          HMap.get.leaf(~K, ~V, ~eq, U32.is_eq(oldhash, hash), entries, k)
        case HBranch{lo, hi} True{}:
          +next = (mask << 1n : U32)
          HMap.get.step(~K, ~V, ~eq, p, next, lo, HMap.low(hash, next), hash, k)
        case HBranch{lo, hi} False{}:
          +next = (mask << 1n : U32)
          HMap.get.step(~K, ~V, ~eq, p, next, hi, HMap.low(hash, next), hash, k)

def HMap.get.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, +hash: U32, k: K
) -> Maybe<&2, V>:
  HMap.get.step(~K, ~V, ~eq, n, mask, m, HMap.low(hash, mask), hash, k)

def HMap.get(
  ~K: Data, ~V: Data, ~hash: K -> U32, ~eq: K -> K -> Bool,
  m: HMap<K, V>, +k: K
) -> Maybe<&2, V>:
  HMap.get.go(~K, ~V, ~eq, 32n, 1, m, hash(k), k)

# An emptied bucket becomes HNil.
def HMap.leaf(-K: Data, -V: Data, +hash: U32, xs: List<&2, Entry<K, V>>) -> HMap<K, V>:
  match xs:
    case Nil{}:
      HNil{}
    case Con{e, rest}:
      HLeaf{hash, e <> rest}

# Rebuilds a branch; one with two empty subtries becomes HNil.
def HMap.join(-K: Data, -V: Data, lo: HMap<K, V>, hi: HMap<K, V>) -> HMap<K, V>:
  match lo:
    case HNil{}:
      match hi:
        case HNil{}:
          HNil{}
        case HLeaf{h, es}:
          HBranch{HNil{}, HLeaf{h, es}}
        case HBranch{a, b}:
          HBranch{HNil{}, HBranch{a, b}}
    case HLeaf{h, es}:
      HBranch{HLeaf{h, es}, hi}
    case HBranch{a, b}:
      HBranch{HBranch{a, b}, hi}

def HMap.del.leaf(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool, same: Bool,
  oldhash: U32, entries: List<&2, Entry<K, V>>, k: K
) -> HMap<K, V>:
  match same:
    case True{}:
      HMap.leaf(K, V, oldhash, HMap.entries.del(~K, ~V, ~eq, entries, k))
    case False{}:
      HLeaf{oldhash, entries}

def HMap.del.step(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, low: Bool, +hash: U32, k: K
) -> HMap<K, V>:
  match n:
    case 0n:
      match m:
        case HNil{}:
          HNil{}
        case HLeaf{oldhash, entries}:
          HMap.leaf(K, V, oldhash, HMap.entries.del(~K, ~V, ~eq, entries, k))
        case HBranch{lo, hi}:
          HBranch{lo, hi}
    case 1n+p:
      match m low:
        case HNil{} _:
          HNil{}
        case HLeaf{+oldhash, entries} _:
          HMap.del.leaf(~K, ~V, ~eq, U32.is_eq(oldhash, hash), oldhash, entries, k)
        case HBranch{lo, hi} True{}:
          +next = (mask << 1n : U32)
          HMap.join(K, V, HMap.del.step(~K, ~V, ~eq, p, next, lo, HMap.low(hash, next), hash, k), hi)
        case HBranch{lo, hi} False{}:
          +next = (mask << 1n : U32)
          HMap.join(K, V, lo, HMap.del.step(~K, ~V, ~eq, p, next, hi, HMap.low(hash, next), hash, k))

def HMap.del.go(
  ~K: Data, ~V: Data, ~eq: K -> K -> Bool,
  n: Nat, +mask: U32, m: HMap<K, V>, +hash: U32, k: K
) -> HMap<K, V>:
  HMap.del.step(~K, ~V, ~eq, n, mask, m, HMap.low(hash, mask), hash, k)

def HMap.del(
  ~K: Data, ~V: Data, ~hash: K -> U32, ~eq: K -> K -> Bool,
  m: HMap<K, V>, +k: K
) -> HMap<K, V>:
  HMap.del.go(~K, ~V, ~eq, 32n, 1, m, hash(k), k)

def HMap.size(-K: Data, -V: Data, m: HMap<K, V>) -> Nat:
  match m:
    case HNil{}:
      0n
    case HLeaf{hash, entries}:
      List.length(&2, Entry<K, V>, entries)
    case HBranch{lo, hi}:
      Nat.add(HMap.size(K, V, lo), HMap.size(K, V, hi))
