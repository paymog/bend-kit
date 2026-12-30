# Cache validity: expiry, negative results, invalidation, and generation-safe fetch completion. Source: https://github.com/paymog/bend-kit/tree/main/cache
import Base
import bend-kit-collections@0.4.1.0/omap.bend as OMap
import bend-kit-collections@0.4.1.0/order.bend as Order

# How long a result stays fresh, in the units of the caller's clock.
type Policy is Data:
  Policy{ttl: Nat, negative_ttl: Nat}

# What one fetch found upstream: a value at an upstream version, or nothing.
type Found<-V: Data> is Data:
  Found{version: Nat, value: V}
  Missing{}

# A cached result. It serves a read at `now` only while now < expires.
type Entry<-V: Data> is Data:
  Hit{version: Nat, value: V, expires: Nat}
  Miss{expires: Nat}

# The state of one key. Fetches take the generations floor, floor+1, ..., next-1.
# A completion lands only when floor <= its generation < next. It then raises
# floor past its generation, so no older fetch can land after it.
type Slot<-V: Data> is Data:
  Slot{next: Nat, floor: Nat, entry: Maybe<&2, Entry<V>>}

# One fetch in flight: its key, its generation, and the clock when it started.
# It is affine, so it completes at most once.
type Ticket is Type:
  Ticket{key: String, gen: Nat, at: Nat}

type Cache<-V: Data> is Data:
  Cache{policy: Policy, slots: OMap.OMap<String, Slot<V>>}

# Slot
# ----

def Slot.new(-V: Data) -> Slot<V>:
  Slot{0n, 0n, None{}}

def Entry.expires(-V: Data, e: Entry<V>) -> Nat:
  match e:
    case Hit{v, x, t}:
      t
    case Miss{t}:
      t

# The entry for a result fetched at `at`. Its age counts from the fetch start.
def Entry.of(-V: Data, r: Found<V>, p: Policy, at: Nat) -> Entry<V>:
  match r:
    case Found{v, x}:
      Policy{ttl, neg} = p
      Hit{v, x, Nat.add(at, ttl)}
    case Missing{}:
      Policy{ttl, neg} = p
      Miss{Nat.add(at, neg)}

def Slot.serve(-V: Data, fresh: Bool, e: Entry<V>) -> Maybe<&2, Entry<V>>:
  match fresh:
    case True{}:
      Some{e}
    case False{}:
      None{}

def Slot.lookup(-V: Data, m: Maybe<&2, Entry<V>>, now: Nat) -> Maybe<&2, Entry<V>>:
  match m:
    case None{}:
      None{}
    case Some{+e}:
      Slot.serve(V, Nat.is_lt(now, Entry.expires(V, e)), e)

# The fresh entry at `now`, or None when the caller must fetch.
def Slot.read(-V: Data, s: Slot<V>, now: Nat) -> Maybe<&2, Entry<V>>:
  Slot{n, f, m} = s
  Slot.lookup(V, m, now)

# Takes the next generation for a new fetch.
def Slot.start(-V: Data, s: Slot<V>) -> Nat & Slot<V>:
  Slot{+n, f, m} = s
  (n, Slot{1n+n, f, m})

def Slot.complete.if(-V: Data, ok: Bool, n: Nat, f: Nat, m: Maybe<&2, Entry<V>>, g: Nat, e: Entry<V>) -> Slot<V>:
  match ok:
    case True{}:
      Slot{n, 1n+g, Some{e}}
    case False{}:
      Slot{n, f, m}

# Stores the result of fetch g, unless g is stale or was never issued.
def Slot.complete(-V: Data, p: Policy, s: Slot<V>, +g: Nat, at: Nat, r: Found<V>) -> Slot<V>:
  Slot{+n, +f, m} = s
  Slot.complete.if(V, Nat.is_le(f, g) && Nat.is_lt(g, n), n, f, m, g, Entry.of(V, r, p, at))

# Drops the entry and voids every fetch issued so far.
def Slot.invalidate(-V: Data, s: Slot<V>) -> Slot<V>:
  Slot{+n, f, m} = s
  Slot{n, n, None{}}

# Drops the entry. The generations stay, so no fetch that was stale before is accepted after.
def Slot.evict(-V: Data, s: Slot<V>) -> Slot<V>:
  Slot{n, f, m} = s
  Slot{n, f, None{}}

# Cache
# -----

def Cache.new(-V: Data, p: Policy) -> Cache<V>:
  Cache{p, OMap.OMap.new(String, Slot<V>)}

def Cache.slot(~V: Data, slots: OMap.OMap<String, Slot<V>>, key: String) -> Slot<V>:
  Maybe.default(&2, Slot<V>, OMap.OMap.get(~String, ~Slot<V>, ~Order.string, slots, key), Slot.new(V))

def Cache.put(~V: Data, p: Policy, slots: OMap.OMap<String, Slot<V>>, key: String, s: Slot<V>) -> Cache<V>:
  Cache{p, OMap.OMap.put(~String, ~Slot<V>, ~Order.string, slots, key, s)}

# The fresh entry for key at `now`, or None when the caller must fetch.
def Cache.read(~V: Data, c: Cache<V>, key: String, now: Nat) -> Maybe<&2, Entry<V>>:
  Cache{p, slots} = c
  Slot.read(V, Cache.slot(~V, slots, key), now)

# A write needs both the old generation and the new tree. Return them together
# so start and complete each search the tree just once.
type Write<-V: Data> is Data:
  Start{}
  Complete{policy: Policy, gen: Nat, at: Nat, result: Found<V>}
  Invalidate{}
  Evict{}

def change(-V: Data, w: Write<V>, s: Slot<V>) -> Nat & Slot<V>:
  match w:
    case Start{}:
      Slot.start(V, s)
    case Complete{p, g, at, r}:
      (0n, Slot.complete(V, p, s, g, at, r))
    case Invalidate{}:
      (0n, Slot.invalidate(V, s))
    case Evict{}:
      (0n, Slot.evict(V, s))

def compare(-V: Data, m: OMap.OMap<String, Slot<V>>, k: String) -> Cmp:
  match m:
    case OMap.OTip{}:
      EQ{}
    case OMap.OBin{n, key, s, lo, hi}:
      Order.string(k, key)

def replace(-V: Data, n: U32, key: String, r: Nat & Slot<V>, lo: OMap.OMap<String, Slot<V>>, hi: OMap.OMap<String, Slot<V>>) -> Nat & OMap.OMap<String, Slot<V>>:
  (g, v) = r
  (g, OMap.OBin{n, key, v, lo, hi})

def left(-V: Data, key: String, s: Slot<V>, r: Nat & OMap.OMap<String, Slot<V>>, hi: OMap.OMap<String, Slot<V>>) -> Nat & OMap.OMap<String, Slot<V>>:
  (g, lo) = r
  (g, OMap.OMap.balance(String, Slot<V>, key, s, lo, hi))

def right(-V: Data, key: String, s: Slot<V>, lo: OMap.OMap<String, Slot<V>>, r: Nat & OMap.OMap<String, Slot<V>>) -> Nat & OMap.OMap<String, Slot<V>>:
  (g, hi) = r
  (g, OMap.OMap.balance(String, Slot<V>, key, s, lo, hi))

def update(-V: Data, m: OMap.OMap<String, Slot<V>>, c: Cmp, +k: String, w: Write<V>) -> Nat & OMap.OMap<String, Slot<V>>:
  match m c:
    case OMap.OTip{} _:
      replace(V, 1, k, change(V, w, Slot.new(V)), OMap.OTip{}, OMap.OTip{})
    case OMap.OBin{n, key, s, +lo, hi} LT{}:
      left(V, key, s, update(V, lo, compare(V, lo, k), k, w), hi)
    case OMap.OBin{n, key, s, lo, hi} EQ{}:
      replace(V, n, key, change(V, w, s), lo, hi)
    case OMap.OBin{n, key, s, lo, +hi} GT{}:
      right(V, key, s, lo, update(V, hi, compare(V, hi, k), k, w))

def issue(-V: Data, p: Policy, key: String, at: Nat, r: Nat & OMap.OMap<String, Slot<V>>) -> Ticket & Cache<V>:
  (g, m) = r
  (Ticket{key, g, at}, Cache{p, m})

# Starts a fetch of key at clock `at`. Fetch upstream, then pass the ticket to complete.
def Cache.start(~V: Data, c: Cache<V>, +key: String, at: Nat) -> Ticket & Cache<V>:
  Cache{p, +slots} = c
  issue(V, p, key, at, update(V, slots, compare(V, slots, key), key, Start{}))

def write(-V: Data, p: Policy, +slots: OMap.OMap<String, Slot<V>>, +key: String, w: Write<V>) -> Cache<V>:
  Cache{p, Pair.snd(Nat, OMap.OMap<String, Slot<V>>, update(V, slots, compare(V, slots, key), key, w))}

# Stores what the ticket's fetch found. A stale ticket changes nothing.
def Cache.complete(~V: Data, c: Cache<V>, t: Ticket, r: Found<V>) -> Cache<V>:
  Cache{+p, slots} = c
  Ticket{key, g, at} = t
  write(V, p, slots, key, Complete{p, g, at, r})

# Drops key's entry and voids its fetches in flight.
def Cache.invalidate(~V: Data, c: Cache<V>, key: String) -> Cache<V>:
  Cache{p, slots} = c
  write(V, p, slots, key, Invalidate{})

# Drops key's entry. Its generations stay, so stale fetches stay stale.
def Cache.evict(~V: Data, c: Cache<V>, key: String) -> Cache<V>:
  Cache{p, slots} = c
  write(V, p, slots, key, Evict{})
