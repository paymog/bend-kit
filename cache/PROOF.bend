import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import ./cache.bend as C
import bend-kit-collections@0.4.0.0/omap.bend as OMap
import bend-kit-collections@0.4.0.0/order.bend as Order
import bend-kit-collections@0.4.0.0/LAWS.bend as CL
import bend-kit-collections@0.4.0.0/PROOF.bend as CP
import ./LAWS.bend as Laws
import ./trace-proof.bend as Trace

# Bool and order lemmas
# ---------------------

def not_true(x: Bool, e: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(e))
    case False{}:
      {==}

def and_left(x: Bool, -y: Bool, e: {Bool.and(x, y) == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      e

def and_right(x: Bool, -y: Bool, e: {Bool.and(x, y) == True{} : Bool}) -> {y == True{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      Empty.absurd({y == True{} : Bool}, MBool.false_ne_true()(e))

# a < b gives a + 1 <= b.
def lt_succ(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> MNat.le(1n+a, b):
  %MNat.is_lt_eq_succ_le(a, b) : {_ == True{} : Bool}
  h

def lt_le(+a: Nat, +b: Nat, +c: Nat, ab: MNat.lt(a, b), bc: MNat.le(b, c)) -> MNat.lt(a, c):
  %Equal.sym(Bool, Nat.is_lt(a, c), Nat.is_le(1n+a, c), MNat.is_lt_eq_succ_le(a, c)) : {_ == True{} : Bool}
  MNat.le_trans(1n+a, b, c, lt_succ(a, b, ab), bc)

# a < b gives not (b <= a).
def le_false(+a: Nat, +b: Nat, h: MNat.lt(a, b)) -> {Nat.is_le(b, a) == False{} : Bool}:
  not_true(Nat.is_le(b, a), Equal.trans(Bool, Bool.not(Nat.is_le(b, a)), Nat.is_lt(a, b), True{}, MNat.not_is_le(b, a), h))

# Expiry
# ------

def read_fresh.serve(-V: Data, b: Bool, +now: Nat, +e: C.Entry<V>, eb: {Nat.is_lt(now, C.Entry.expires(V, e)) == b : Bool}) -> {Laws.fresh(V, C.Slot.serve(V, b, e), now) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      {==}

def read_fresh.go(-V: Data, m: Maybe<&2, C.Entry<V>>, +now: Nat) -> {Laws.fresh(V, C.Slot.lookup(V, m, now), now) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+e}:
      read_fresh.serve(V, Nat.is_lt(now, C.Entry.expires(V, e)), now, e, {==})

def Laws.read_fresh(V, s, now):
  match s:
    case C.Slot{n, f, m}:
      read_fresh.go(V, m, now)

def serve_fresh(-V: Data, +e: C.Entry<V>, +now: Nat, h: MNat.lt(now, C.Entry.expires(V, e))) ->
  {C.Slot.serve(V, Nat.is_lt(now, C.Entry.expires(V, e)), e) == Some{e} : Maybe<&2, C.Entry<V>>}:
  %Equal.sym(Bool, Nat.is_lt(now, C.Entry.expires(V, e)), True{}, h) :
    {C.Slot.serve(V, _, e) == Some{e} : Maybe<&2, C.Entry<V>>}
  {==}

def deny_expired(-V: Data, +e: C.Entry<V>, +now: Nat, h: MNat.le(C.Entry.expires(V, e), now)) ->
  {C.Slot.serve(V, Nat.is_lt(now, C.Entry.expires(V, e)), e) == None{} : Maybe<&2, C.Entry<V>>}:
  +x = C.Entry.expires(V, e)
  %Equal.sym(Bool, Nat.is_lt(now, x), False{}, MNat.not_lt_of_le(x, now, h)) :
    {C.Slot.serve(V, _, e) == None{} : Maybe<&2, C.Entry<V>>}
  {==}

# Generations
# -----------

def step_valid.complete(-V: Data, b: Bool, +n: Nat, +f: Nat, -m: Maybe<&2, C.Entry<V>>, +g: Nat, -e: C.Entry<V>, eb: {Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n)) == b : Bool}, h: MNat.le(f, n)) -> Laws.valid(V, C.Slot.complete.if(V, b, n, f, m, g, e)):
  match b:
    case True{}:
      lt_succ(g, n, and_right(Nat.is_le(f, g), Nat.is_lt(g, n), eb))
    case False{}:
      h

def step_valid(-V: Data, +p: C.Policy, o: Laws.Op<V>, s: C.Slot<V>, h: Laws.valid(V, s)) -> Laws.valid(V, Laws.step(V, p, o, s)):
  match o s:
    case Laws.Start{} C.Slot{+n, +f, m}:
      MNat.le_trans(f, n, 1n+n, h, MNat.le_succ(n))
    case Laws.Complete{+g, at, r} C.Slot{+n, +f, m}:
      step_valid.complete(V, Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n)), n, f, m, g, C.Entry.of(V, r, p, at), {==}, h)
    case Laws.Invalidate{} C.Slot{+n, f, m}:
      MNat.le_refl(n)
    case Laws.Evict{} C.Slot{n, f, m}:
      h

def Laws.run_valid(V, os, p, s, h):
  match os:
    case Nil{}:
      h
    case Con{o, t}:
      +s = s
      +o = o
      Laws.run_valid(V, t, p, Laws.step(V, p, o, s), step_valid(V, p, o, s, h))

def step_floor.complete(-V: Data, b: Bool, +n: Nat, +f: Nat, -m: Maybe<&2, C.Entry<V>>, +g: Nat, -e: C.Entry<V>, eb: {Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n)) == b : Bool}) -> MNat.le(f, Laws.floor(V, C.Slot.complete.if(V, b, n, f, m, g, e))):
  match b:
    case True{}:
      MNat.le_trans(f, g, 1n+g, and_left(Nat.is_le(f, g), Nat.is_lt(g, n), eb), MNat.le_succ(g))
    case False{}:
      MNat.le_refl(f)

def step_floor(-V: Data, +p: C.Policy, o: Laws.Op<V>, s: C.Slot<V>, h: Laws.valid(V, s)) -> MNat.le(Laws.floor(V, s), Laws.floor(V, Laws.step(V, p, o, s))):
  match o s:
    case Laws.Start{} C.Slot{n, +f, m}:
      MNat.le_refl(f)
    case Laws.Complete{+g, at, r} C.Slot{+n, +f, m}:
      step_floor.complete(V, Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n)), n, f, m, g, C.Entry.of(V, r, p, at), {==})
    case Laws.Invalidate{} C.Slot{n, f, m}:
      h
    case Laws.Evict{} C.Slot{n, +f, m}:
      MNat.le_refl(f)

def Laws.run_floor(V, os, p, s, h):
  match os:
    case Nil{}:
      MNat.le_refl(Laws.floor(V, s))
    case Con{o, +t}:
      +s = s
      +o = o
      +h = h
      MNat.le_trans(Laws.floor(V, s), Laws.floor(V, Laws.step(V, p, o, s)), Laws.floor(V, Laws.run(V, t, p, Laws.step(V, p, o, s))),
        step_floor(V, p, o, s, h),
        Laws.run_floor(V, t, p, Laws.step(V, p, o, s), step_valid(V, p, o, s, h)))

def Laws.complete_lands(V, p, n, f, m, g, at, r, hf, hn):
  %Equal.sym(Bool, Nat.is_le(f, g), True{}, hf) : {C.Slot.complete.if(V, Bool.and(_, Nat.is_lt(g, n)), n, f, m, g, C.Entry.of(V, r, p, at)) == C.Slot{n, 1n+g, Some{C.Entry.of(V, r, p, at)}} : C.Slot<V>}
  %Equal.sym(Bool, Nat.is_lt(g, n), True{}, hn) : {C.Slot.complete.if(V, _, n, f, m, g, C.Entry.of(V, r, p, at)) == C.Slot{n, 1n+g, Some{C.Entry.of(V, r, p, at)}} : C.Slot<V>}
  {==}

def Laws.start_lands(V, p, n, f, m, h, at, r):
  Laws.complete_lands(V, p, 1n+n, f, m, n, at, r, h, MNat.lt_succ_self(n))

def Laws.complete_stale(V, p, s, g, at, r, h):
  match s:
    case C.Slot{+n, +f, m}:
      %Equal.sym(Bool, Nat.is_le(f, g), False{}, le_false(g, f, h)) : {C.Slot.complete.if(V, Bool.and(_, Nat.is_lt(g, n)), n, f, m, g, C.Entry.of(V, r, p, at)) == C.Slot{n, f, m} : C.Slot<V>}
      {==}

def Laws.stale_forever(V, os, p, s, h, g, at, r, e):
  +os = os
  Laws.complete_stale(V, p, Laws.run(V, os, p, s), g, at, r,
    lt_le(g, Laws.floor(V, s), Laws.floor(V, Laws.run(V, os, p, s)), e, Laws.run_floor(V, os, p, s, h)))

# Invalidation
# ------------

def Laws.invalidate_forever(V, os, p, s, g, at, r, e):
  match s:
    case C.Slot{+n, f, m}:
      Laws.stale_forever(V, os, p, C.Slot{n, n, None{}}, MNat.le_refl(n), g, at, r, e)

# Negative results
# ----------------

def Laws.negative_served(V, ttl, neg, n, f, m, g, at, hf, hn, now, h):
  +ttl = ttl
  +n = n
  %Equal.sym(C.Slot<V>, C.Slot.complete(V, C.Policy{ttl, neg}, C.Slot{n, f, m}, g, at, C.Missing{}), C.Slot{n, 1n+g, Some{C.Miss{Nat.add(at, neg)}}}, Laws.complete_lands(V, C.Policy{ttl, neg}, n, f, m, g, at, C.Missing{}, hf, hn)) : {C.Slot.read(V, _, now) == Some{C.Miss{Nat.add(at, neg)}} : Maybe<&2, C.Entry<V>>}
  serve_fresh(V, C.Miss{Nat.add(at, neg)}, now, h)

def Laws.negative_expires(V, ttl, neg, n, f, m, g, at, hf, hn, now, h):
  +ttl = ttl
  +n = n
  %Equal.sym(C.Slot<V>, C.Slot.complete(V, C.Policy{ttl, neg}, C.Slot{n, f, m}, g, at, C.Missing{}), C.Slot{n, 1n+g, Some{C.Miss{Nat.add(at, neg)}}}, Laws.complete_lands(V, C.Policy{ttl, neg}, n, f, m, g, at, C.Missing{}, hf, hn)) : {C.Slot.read(V, _, now) == None{} : Maybe<&2, C.Entry<V>>}
  deny_expired(V, C.Miss{Nat.add(at, neg)}, now, h)

# Eviction
# --------

def evict_same.complete(-V: Data, b: Bool, -t: List<&2, Laws.Op<V>>, -p: C.Policy, -n: Nat, -f: Nat, -e1: Maybe<&2, C.Entry<V>>, -e2: Maybe<&2, C.Entry<V>>, -g: Nat, -e: C.Entry<V>,
  ih: {C.Slot.evict(V, Laws.run(V, t, p, C.Slot{n, f, e1})) == C.Slot.evict(V, Laws.run(V, t, p, C.Slot{n, f, e2})) : C.Slot<V>})
  -> {C.Slot.evict(V, Laws.run(V, t, p, C.Slot.complete.if(V, b, n, f, e1, g, e))) == C.Slot.evict(V, Laws.run(V, t, p, C.Slot.complete.if(V, b, n, f, e2, g, e))) : C.Slot<V>}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

# Two slots that differ only in their entry agree, up to the entry, after any operations.
def evict_same(-V: Data, os: List<&2, Laws.Op<V>>, +p: C.Policy, +n: Nat, +f: Nat, -e1: Maybe<&2, C.Entry<V>>, -e2: Maybe<&2, C.Entry<V>>)
  -> {C.Slot.evict(V, Laws.run(V, os, p, C.Slot{n, f, e1})) == C.Slot.evict(V, Laws.run(V, os, p, C.Slot{n, f, e2})) : C.Slot<V>}:
  match os:
    case Nil{}:
      {==}
    case Con{o, +t}:
      match o:
        case Laws.Start{}:
          evict_same(V, t, p, 1n+n, f, e1, e2)
        case Laws.Complete{+g, at, r}:
          evict_same.complete(V, Bool.and(Nat.is_le(f, g), Nat.is_lt(g, n)), t, p, n, f, e1, e2, g, C.Entry.of(V, r, p, at), evict_same(V, t, p, n, f, e1, e2))
        case Laws.Invalidate{}:
          {==}
        case Laws.Evict{}:
          {==}

def Laws.evict_only_availability(V, os, p, s):
  match s:
    case C.Slot{n, f, m}:
      evict_same(V, os, p, n, f, None{}, m)

# Keys
# ----

# The slot that one operation on key stores back.
def next(~V: Data, o: Laws.Op<V>, p: C.Policy, slots: OMap.OMap<String, C.Slot<V>>, +key: String) -> C.Slot<V>:
  match o:
    case Laws.Start{}:
      Pair.snd(Nat, C.Slot<V>, C.Slot.start(V, C.Cache.slot(~V, slots, key)))
    case Laws.Complete{g, at, r}:
      C.Slot.complete(V, p, C.Cache.slot(~V, slots, key), g, at, r)
    case Laws.Invalidate{}:
      C.Slot.invalidate(V, C.Cache.slot(~V, slots, key))
    case Laws.Evict{}:
      C.Slot.evict(V, C.Cache.slot(~V, slots, key))

# A fused update returns the generation and the same tree as a lookup and put.
def replaced(-V: Data, +n: U32, +key: String, r: Nat & C.Slot<V>, +lo: OMap.OMap<String, C.Slot<V>>, +hi: OMap.OMap<String, C.Slot<V>>) ->
    {C.replace(V, n, key, r, lo, hi) == (Pair.fst(Nat, C.Slot<V>, r), OMap.OBin{n, key, Pair.snd(Nat, C.Slot<V>, r), lo, hi}) : Nat & OMap.OMap<String, C.Slot<V>>}:
  match r:
    case (g, v): {==}

def model(~V: Data, +m: OMap.OMap<String, C.Slot<V>>, +k: String, +w: C.Write<V>) -> Nat & OMap.OMap<String, C.Slot<V>>:
  (Pair.fst(Nat, C.Slot<V>, C.change(V, w, C.Cache.slot(~V, m, k))), OMap.OMap.put(~String, ~C.Slot<V>, ~Order.string, m, k, Pair.snd(Nat, C.Slot<V>, C.change(V, w, C.Cache.slot(~V, m, k)))))

def node(~V: Data, +c: Cmp, +n: U32, +key: String, +s: C.Slot<V>, +lo: OMap.OMap<String, C.Slot<V>>, +hi: OMap.OMap<String, C.Slot<V>>, +k: String, +w: C.Write<V>) -> Nat & OMap.OMap<String, C.Slot<V>>:
  +old = Maybe.default(&2, C.Slot<V>, OMap.Cmp.case(Maybe<&2, C.Slot<V>>, c,
    u => OMap.OMap.get(~String, ~C.Slot<V>, ~Order.string, lo, k), u => Some{s},
    u => OMap.OMap.get(~String, ~C.Slot<V>, ~Order.string, hi, k)), C.Slot.new(V))
  +v = Pair.snd(Nat, C.Slot<V>, C.change(V, w, old))
  (Pair.fst(Nat, C.Slot<V>, C.change(V, w, old)), OMap.Cmp.case(OMap.OMap<String, C.Slot<V>>, c,
    u => OMap.OMap.balance(String, C.Slot<V>, key, s, OMap.OMap.put(~String, ~C.Slot<V>, ~Order.string, lo, k, v), hi),
    u => OMap.OBin{n, key, v, lo, hi},
    u => OMap.OMap.balance(String, C.Slot<V>, key, s, lo, OMap.OMap.put(~String, ~C.Slot<V>, ~Order.string, hi, k, v))))

def update_model(~V: Data, +m: OMap.OMap<String, C.Slot<V>>, +k: String, +w: C.Write<V>) ->
    {C.update(V, m, C.compare(V, m, k), k, w) == model(~V, m, k, w) : Nat & OMap.OMap<String, C.Slot<V>>}:
  match m:
    case OMap.OTip{}:
      replaced(V, 1, k, C.change(V, w, C.Slot.new(V)), OMap.OTip{}, OMap.OTip{})
    case OMap.OBin{+n, +key, +s, +lo, +hi}:
      CP.split(c => {C.update(V, OMap.OBin{n, key, s, lo, hi}, c, k, w) == node(~V, c, n, key, s, lo, hi, k, w) : Nat & OMap.OMap<String, C.Slot<V>>}, Order.string(k, key),
        e => Equal.cong(Nat & OMap.OMap<String, C.Slot<V>>, Nat & OMap.OMap<String, C.Slot<V>>, r => C.left(V, key, s, r, hi),
          C.update(V, lo, C.compare(V, lo, k), k, w), model(~V, lo, k, w), update_model(~V, lo, k, w)),
        e => replaced(V, n, key, C.change(V, w, s), lo, hi),
        e => Equal.cong(Nat & OMap.OMap<String, C.Slot<V>>, Nat & OMap.OMap<String, C.Slot<V>>, r => C.right(V, key, s, lo, r),
          C.update(V, hi, C.compare(V, hi, k), k, w), model(~V, hi, k, w), update_model(~V, hi, k, w)))

def start_put(~V: Data, +p: C.Policy, +slots: OMap.OMap<String, C.Slot<V>>, +key: String) ->
    {Pair.snd(C.Ticket, C.Cache<V>, C.Cache.start(~V, C.Cache{p, slots}, key, 0n)) == C.Cache.put(~V, p, slots, key, next(~V, Laws.Start{}, p, slots, key)) : C.Cache<V>}:
  Equal.cong(Nat & OMap.OMap<String, C.Slot<V>>, C.Cache<V>, r => Pair.snd(C.Ticket, C.Cache<V>, C.issue(V, p, key, 0n, r)),
    C.update(V, slots, C.compare(V, slots, key), key, C.Start{}), model(~V, slots, key, C.Start{}), update_model(~V, slots, key, C.Start{}))

def write_put(~V: Data, +p: C.Policy, +slots: OMap.OMap<String, C.Slot<V>>, +key: String, +w: C.Write<V>) ->
    {C.write(V, p, slots, key, w) == C.Cache.put(~V, p, slots, key, Pair.snd(Nat, C.Slot<V>, C.change(V, w, C.Cache.slot(~V, slots, key)))) : C.Cache<V>}:
  Equal.cong(Nat & OMap.OMap<String, C.Slot<V>>, C.Cache<V>, r => C.Cache{p, Pair.snd(Nat, OMap.OMap<String, C.Slot<V>>, r)},
    C.update(V, slots, C.compare(V, slots, key), key, w), model(~V, slots, key, w), update_model(~V, slots, key, w))

# Every operation on key reads key's slot and stores one slot back at key.
def apply_put(~V: Data, o: Laws.Op<V>, +p: C.Policy, +slots: OMap.OMap<String, C.Slot<V>>, +key: String)
  -> {Laws.apply(~V, o, C.Cache{p, slots}, key) == C.Cache.put(~V, p, slots, key, next(~V, o, p, slots, key)) : C.Cache<V>}:
  match o:
    case Laws.Start{}:
      start_put(~V, p, slots, key)
    case Laws.Complete{g, at, r}:
      write_put(~V, p, slots, key, C.Complete{p, g, at, r})
    case Laws.Invalidate{}:
      write_put(~V, p, slots, key, C.Invalidate{})
    case Laws.Evict{}:
      write_put(~V, p, slots, key, C.Evict{})

def ne_cmp(+key: String, +other: String, ne: {key != other : String}) -> {Order.string(key, other) != EQ{} : Cmp}:
  e => ne(CL.order_string_eq(key, other, e))

def put_other(
  ~V: Data, p: C.Policy, +slots: OMap.OMap<String, C.Slot<V>>,
  tree: {CL.searchtree(~String, ~C.Slot<V>, ~Order.string, slots) == True{} : Bool},
  +key: String, +other: String, ne: {key != other : String}, +s: C.Slot<V>
) -> {Laws.slot(~V, C.Cache.put(~V, p, slots, key, s), other) == C.Cache.slot(~V, slots, other) : C.Slot<V>}:
  Equal.cong(Maybe<&2, C.Slot<V>>, C.Slot<V>, mm => Maybe.default(&2, C.Slot<V>, mm, C.Slot.new(V)),
    OMap.OMap.get(~String, ~C.Slot<V>, ~Order.string, OMap.OMap.put(~String, ~C.Slot<V>, ~Order.string, slots, key, s), other),
    OMap.OMap.get(~String, ~C.Slot<V>, ~Order.string, slots, other),
    CL.omap_get_put_other_key(~String, ~C.Slot<V>, ~Order.string, ~CL.order_string_refl, ~CL.order_string_eq,
      ~CL.order_string_flip, ~CL.order_string_trans, slots, tree, key, other, ne_cmp(key, other, ne), s))

def Laws.apply_keyed(V, o, c, h, key):
  match c:
    case C.Cache{+p, +slots}:
      %Equal.sym(C.Cache<V>, Laws.apply(~V, o, C.Cache{p, slots}, key), C.Cache.put(~V, p, slots, key, next(~V, o, p, slots, key)), apply_put(~V, o, p, slots, key)) :
        {Laws.keyed(~V, _) == True{} : Bool}
      CL.omap_put_searchtree(~String, ~C.Slot<V>, ~Order.string, ~CL.order_string_refl, ~CL.order_string_eq,
        ~CL.order_string_flip, ~CL.order_string_trans, slots, h, key, next(~V, o, p, slots, key))

def Laws.apply_other_key(V, o, c, h, key, other, ne):
  match c:
    case C.Cache{+p, +slots}:
      %Equal.sym(C.Cache<V>, Laws.apply(~V, o, C.Cache{p, slots}, key), C.Cache.put(~V, p, slots, key, next(~V, o, p, slots, key)), apply_put(~V, o, p, slots, key)) :
        {Laws.slot(~V, _, other) == Laws.slot(~V, C.Cache{p, slots}, other) : C.Slot<V>}
      put_other(~V, p, slots, h, key, other, ne, next(~V, o, p, slots, key))

def Laws.read_trace_model(V, os, p, now):
  Trace.trace(V, os, p, now, 0n, 0n, None{})
