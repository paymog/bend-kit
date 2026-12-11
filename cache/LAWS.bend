import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./cache.bend as C
import bend-kit-collections@0.1.6.0/LAWS.bend as CL
import bend-kit-collections@0.1.6.0/order.bend as Order

# One operation on one key, in the order the cache sees it.
type Op<-V: Data> is Data:
  Start{}
  Complete{gen: Nat, at: Nat, found: C.Found<V>}
  Invalidate{}
  Evict{}

def step(-V: Data, p: C.Policy, o: Op<V>, s: C.Slot<V>) -> C.Slot<V>:
  match o:
    case Start{}:
      Pair.snd(Nat, C.Slot<V>, C.Slot.start(V, s))
    case Complete{g, at, r}:
      C.Slot.complete(V, p, s, g, at, r)
    case Invalidate{}:
      C.Slot.invalidate(V, s)
    case Evict{}:
      C.Slot.evict(V, s)

# The slot after each operation of os, in order.
def run(-V: Data, os: List<&2, Op<V>>, +p: C.Policy, s: C.Slot<V>) -> C.Slot<V>:
  match os:
    case Nil{}:
      s
    case Con{o, t}:
      run(V, t, p, step(V, p, o, s))

def next(-V: Data, s: C.Slot<V>) -> Nat:
  C.Slot{n, f, m} = s
  n

def floor(-V: Data, s: C.Slot<V>) -> Nat:
  C.Slot{n, f, m} = s
  f

# Every reachable slot has floor <= next.
def valid(-V: Data, +s: C.Slot<V>) -> Data:
  MNat.le(floor(V, s), next(V, s))

# A read answer is fresh at now: None, or an entry that has not expired.
def fresh(-V: Data, r: Maybe<&2, C.Entry<V>>, +now: Nat) -> Bool:
  match r:
    case None{}:
      True{}
    case Some{e}:
      Nat.is_lt(now, C.Entry.expires(V, e))

# Expiry
# ------

# A read never serves an expired entry.
law read_fresh:
  for -V: Data
  for s: C.Slot<V>
  for +now: Nat
  {fresh(V, C.Slot.read(V, s, now), now) == True{} : Bool}

# Generations
# -----------

# Every operation keeps a slot valid.
law run_valid:
  for -V: Data
  for os: List<&2, Op<V>>
  for +p: C.Policy
  for s: C.Slot<V>
  for h: valid(V, s)
  valid(V, run(V, os, p, s))

# The floor never goes down.
law run_floor:
  for -V: Data
  for os: List<&2, Op<V>>
  for +p: C.Policy
  for s: C.Slot<V>
  for h: valid(V, s)
  MNat.le(floor(V, s), floor(V, run(V, os, p, s)))

# A fresh fetch lands: its result is stored and the floor passes it.
law start_lands:
  for -V: Data
  for p: C.Policy
  for +n: Nat
  for f: Nat
  for m: Maybe<&2, C.Entry<V>>
  for h: MNat.le(f, n)
  for at: Nat
  for r: C.Found<V>
  {C.Slot.complete(V, p, Pair.snd(Nat, C.Slot<V>, C.Slot.start(V, C.Slot{n, f, m})), Pair.fst(Nat, C.Slot<V>, C.Slot.start(V, C.Slot{n, f, m})), at, r)
   == C.Slot{1n+n, 1n+n, Some{C.Entry.of(V, r, p, at)}} : C.Slot<V>}

# A completion of an issued generation at or above the floor is stored.
law complete_lands:
  for -V: Data
  for p: C.Policy
  for n: Nat
  for f: Nat
  for m: Maybe<&2, C.Entry<V>>
  for +g: Nat
  for at: Nat
  for r: C.Found<V>
  for hf: MNat.le(f, g)
  for hn: MNat.lt(g, n)
  {C.Slot.complete(V, p, C.Slot{n, f, m}, g, at, r) == C.Slot{n, 1n+g, Some{C.Entry.of(V, r, p, at)}} : C.Slot<V>}

# A completion below the floor changes nothing.
law complete_stale:
  for -V: Data
  for p: C.Policy
  for +s: C.Slot<V>
  for +g: Nat
  for at: Nat
  for r: C.Found<V>
  for h: MNat.lt(g, floor(V, s))
  {C.Slot.complete(V, p, s, g, at, r) == s : C.Slot<V>}

# Once stale, a generation stays stale: after any operations, its completion changes nothing.
law stale_forever:
  for -V: Data
  for os: List<&2, Op<V>>
  for +p: C.Policy
  for +s: C.Slot<V>
  for h: valid(V, s)
  for +g: Nat
  for at: Nat
  for r: C.Found<V>
  for e: MNat.lt(g, floor(V, s))
  {C.Slot.complete(V, p, run(V, os, p, s), g, at, r) == run(V, os, p, s) : C.Slot<V>}

# Invalidation
# ------------

# A fetch issued before an invalidation never lands, whatever follows it.
law invalidate_forever:
  for -V: Data
  for os: List<&2, Op<V>>
  for +p: C.Policy
  for +s: C.Slot<V>
  for +g: Nat
  for at: Nat
  for r: C.Found<V>
  for e: MNat.lt(g, next(V, s))
  {C.Slot.complete(V, p, run(V, os, p, C.Slot.invalidate(V, s)), g, at, r) == run(V, os, p, C.Slot.invalidate(V, s)) : C.Slot<V>}

# Negative results
# ----------------

# A Missing result is served as a Miss until at + negative_ttl.
law negative_served:
  for -V: Data
  for ttl: Nat
  for +neg: Nat
  for n: Nat
  for f: Nat
  for m: Maybe<&2, C.Entry<V>>
  for +g: Nat
  for +at: Nat
  for hf: MNat.le(f, g)
  for hn: MNat.lt(g, n)
  for +now: Nat
  for h: MNat.lt(now, Nat.add(at, neg))
  {C.Slot.read(V, C.Slot.complete(V, C.Policy{ttl, neg}, C.Slot{n, f, m}, g, at, C.Missing{}), now)
   == Some{C.Miss{Nat.add(at, neg)}} : Maybe<&2, C.Entry<V>>}

# From at + negative_ttl on, a Missing result is not served.
law negative_expires:
  for -V: Data
  for ttl: Nat
  for +neg: Nat
  for n: Nat
  for f: Nat
  for m: Maybe<&2, C.Entry<V>>
  for +g: Nat
  for +at: Nat
  for hf: MNat.le(f, g)
  for hn: MNat.lt(g, n)
  for +now: Nat
  for h: MNat.le(Nat.add(at, neg), now)
  {C.Slot.read(V, C.Slot.complete(V, C.Policy{ttl, neg}, C.Slot{n, f, m}, g, at, C.Missing{}), now)
   == None{} : Maybe<&2, C.Entry<V>>}

# Eviction
# --------

# Eviction changes only what is cached now. After any operations, the slot
# equals the one without the eviction, up to its entry.
law evict_only_availability:
  for -V: Data
  for os: List<&2, Op<V>>
  for +p: C.Policy
  for s: C.Slot<V>
  {C.Slot.evict(V, run(V, os, p, C.Slot.evict(V, s))) == C.Slot.evict(V, run(V, os, p, s)) : C.Slot<V>}

# Keys
# ----

# The slots form a search tree under the key order. Cache.new gives one, and every operation keeps it.
def keyed(~V: Data, c: C.Cache<V>) -> Bool:
  C.Cache{p, slots} = c
  CL.searchtree(~String, ~C.Slot<V>, ~Order.string, slots)

def slot(~V: Data, c: C.Cache<V>, +key: String) -> C.Slot<V>:
  C.Cache{p, slots} = c
  C.Cache.slot(~V, slots, key)

# One operation on key. Complete takes a ticket for key.
def apply(~V: Data, o: Op<V>, c: C.Cache<V>, +key: String) -> C.Cache<V>:
  match o:
    case Start{}:
      Pair.snd(C.Ticket, C.Cache<V>, C.Cache.start(~V, c, key, 0n))
    case Complete{g, at, r}:
      C.Cache.complete(~V, c, C.Ticket{key, g, at}, r)
    case Invalidate{}:
      C.Cache.invalidate(~V, c, key)
    case Evict{}:
      C.Cache.evict(~V, c, key)

law apply_keyed:
  for ~V: Data
  for +o: Op<V>
  for c: C.Cache<V>
  for h: {keyed(~V, c) == True{} : Bool}
  for +key: String
  {keyed(~V, apply(~V, o, c, key)) == True{} : Bool}

# An operation on one key leaves the slot of every other key as it was.
law apply_other_key:
  for ~V: Data
  for +o: Op<V>
  for +c: C.Cache<V>
  for h: {keyed(~V, c) == True{} : Bool}
  for +key: String
  for +other: String
  for ne: {key != other : String}
  {slot(~V, apply(~V, o, c, key), other) == slot(~V, c, other) : C.Slot<V>}

# The model keeps outstanding tickets explicitly, newest first. Taking a
# ticket returns only the newer ones; an absent ticket changes nothing.
def keep_newer(+g: Nat, pending: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match pending:
    case Nil{}: None{}
    case Con{+i, tail}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Nat.is_eq(g, i), Some{Nil{}},
        Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, xs => i <> xs, keep_newer(g, tail)))

type Selected<-V: Data> is Data:
  Selected{at: Nat, found: C.Found<V>}

type Model<-V: Data> is Data:
  Model{next: Nat, pending: List<&2, Nat>, last: Maybe<&2, Selected<V>>}

def select(-V: Data, +n: Nat, pending: List<&2, Nat>, last: Maybe<&2, Selected<V>>, at: Nat, found: C.Found<V>,
  taken: Maybe<&2, List<&2, Nat>>) -> Model<V>:
  match taken:
    case None{}: Model{n, pending, last}
    case Some{newer}: Model{n, newer, Some{Selected{at, found}}}

def model_step(-V: Data, +o: Op<V>, s: Model<V>) -> Model<V>:
  match o s:
    case Start{} Model{+n, pending, last}: Model{1n+n, n <> pending, last}
    case Complete{+g, at, found} Model{n, +pending, last}: select(V, n, pending, last, at, found, keep_newer(g, pending))
    case Invalidate{} Model{n, _, _}: Model{n, Nil{}, None{}}
    case Evict{} Model{n, pending, _}: Model{n, pending, None{}}

def model_run(-V: Data, os: List<&2, Op<V>>, s: Model<V>) -> Model<V>:
  match os:
    case Nil{}: s
    case Con{o, t}: model_run(V, t, model_step(V, o, s))

def reported(-V: Data, p: C.Policy, chosen: Selected<V>, +now: Nat) -> Maybe<&2, C.Entry<V>>:
  C.Policy{ttl, negative} = p
  Selected{+at, found} = chosen
  match found:
    case C.Found{version, x}:
      +end = Nat.add(at, ttl)
      Bool.pick(Maybe<&2, C.Entry<V>>, Nat.is_lt(now, end), Some{C.Hit{version, x, end}}, None{})
    case C.Missing{}:
      +end = Nat.add(at, negative)
      Bool.pick(Maybe<&2, C.Entry<V>>, Nat.is_lt(now, end), Some{C.Miss{end}}, None{})

def model_read(-V: Data, p: C.Policy, model: Model<V>, +now: Nat) -> Maybe<&2, C.Entry<V>>:
  Model{_, _, last} = model
  match last:
    case None{}: None{}
    case Some{chosen}: reported(V, p, chosen, now)

law read_trace_model:
  for -V: Data
  for +os: List<&2, Op<V>>
  for +p: C.Policy
  for +now: Nat
  {C.Slot.read(V, run(V, os, p, C.Slot.new(V)), now) ==
    model_read(V, p, model_run(V, os, Model{0n, Nil{}, None{}}), now) : Maybe<&2, C.Entry<V>>}
