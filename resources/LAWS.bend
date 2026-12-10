import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./resources.bend as Res

# A grant as copyable data.
type Held is Data:
  Held{owner: Nat, amount: Nat}

def grant(g: Res.Grant) -> Held:
  Res.Grant{o, n} = g
  Held{o, n}

# The pool after a reserve, and the grant it took, if any.
def reserve.view(r: Res.Reserve) -> Res.Pool & Maybe<&2, Held>:
  match r:
    case Res.Took{p, g}:
      (p, Some{grant(g)})
    case Res.Refused{p}:
      (p, None{})

def reserve.pool(r: Res.Reserve) -> Res.Pool:
  match r:
    case Res.Took{p, g}:
      p
    case Res.Refused{p}:
      p

# The pool after a release, and the grant it kept, if any.
def release.view(r: Res.Release) -> Res.Pool & Maybe<&2, Held>:
  match r:
    case Res.Released{p}:
      (p, None{})
    case Res.Kept{p, g}:
      (p, Some{grant(g)})

def release.pool(r: Res.Release) -> Res.Pool:
  match r:
    case Res.Released{p}:
      p
    case Res.Kept{p, g}:
      p

# Reserves, then releases what the reserve took.
def round_trip(r: Res.Reserve) -> Res.Pool:
  match r:
    case Res.Took{p, g}:
      release.pool(Res.release(p, g))
    case Res.Refused{p}:
      p

def split.view(s: Res.Split) -> List<&2, Held>:
  match s:
    case Res.Parts{x, y}:
      [grant(x), grant(y)]
    case Res.Whole{g}:
      [grant(g)]

def combine.view(c: Res.Combine) -> List<&2, Held>:
  match c:
    case Res.Joined{g}:
      [grant(g)]
    case Res.Apart{x, y}:
      [grant(x), grant(y)]

# The sum of the amounts in a view.
def total(xs: List<&2, Held>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Held{o, n} <> t:
      Nat.add(n, total(t))

type Op is Data:
  Take{units: Nat}
  Give{}
  Cut{units: Nat}
  Join{}
  Bury{depth: Nat}

# Each entry is the exact owner and amount returned by a shipped operation.
# Commands consume entries, not caller-supplied grant constructors.
type Trace is Data:
  Trace{pool: Res.Pool, grants: List<&2, Held>}

def reify(g: Held) -> Res.Grant:
  Held{o, n} = g
  Res.Grant{o, n}

def update(result: Res.Pool & Maybe<&2, Held>, rest: List<&2, Held>) -> Trace:
  match result:
    case (p, None{}):
      Trace{p, rest}
    case (p, Some{g}):
      Trace{p, Con{g, rest}}

# Moving the top to any depth permits arbitrary grant selection and order.
def insert(n: Nat, +g: Held, xs: List<&2, Held>) -> List<&2, Held>:
  match n xs:
    case 1n+d Con{x, t}:
      Con{x, insert(d, g, t)}
    case _ _:
      Con{g, xs}

def step(op: Op, +p: Res.Pool, grants: List<&2, Held>) -> Trace:
  match op grants:
    case Take{n} _:
      update(reserve.view(Res.reserve(p, n)), grants)
    case Give{} Con{g, t}:
      update(release.view(Res.release(p, reify(g))), t)
    case Cut{n} Con{g, t}:
      Trace{p, List.append(&2, Held, split.view(Res.split(reify(g), n)), t)}
    case Join{} Con{g, Con{x, t}}:
      Trace{p, List.append(&2, Held, combine.view(Res.combine(reify(g), reify(x))), t)}
    case Bury{n} Con{g, t}:
      Trace{p, insert(n, g, t)}
    case _ _:
      Trace{p, grants}

def next(op: Op, state: Trace) -> Trace:
  Trace{p, grants} = state
  step(op, p, grants)

def run(ops: List<&2, Op>, state: Trace) -> Trace:
  match ops:
    case Nil{}:
      state
    case Con{op, t}:
      run(t, next(op, state))

def accounts(state: Trace) -> Type:
  Trace{p, grants} = state
  {Res.reserved(p) == total(grants) : Nat}

# No grants enter from outside the trace. Every prefix is itself a trace.
law trace_accounting:
  for ops: List<&2, Op>
  for o: Nat
  for c: Nat
  accounts(run(ops, Trace{Res.new(o, c), Nil{}}))

law grant_view_roundtrip:
  for g: Res.Grant
  {reify(grant(g)) == g : Res.Grant}

# A reserve that fits takes exactly n units and grants them.
law reserve_admits:
  for o: Nat
  for c: Nat
  for h: Nat
  for n: Nat
  for e: MNat.le(Nat.add(h, n), c)
  {reserve.view(Res.reserve(Res.Pool{o, c, h}, n)) == (Res.Pool{o, c, Nat.add(h, n)}, Some{Held{o, n}}) : Res.Pool & Maybe<&2, Held>}

# A reserve that does not fit leaves the pool unchanged and grants nothing.
law reserve_rejects:
  for o: Nat
  for c: Nat
  for h: Nat
  for n: Nat
  for e: {Nat.is_le(Nat.add(h, n), c) == False{} : Bool}
  {reserve.view(Res.reserve(Res.Pool{o, c, h}, n)) == (Res.Pool{o, c, h}, None{}) : Res.Pool & Maybe<&2, Held>}

# A reserve on a valid pool never holds more than the capacity.
law reserve_bounded:
  for o: Nat
  for c: Nat
  for h: Nat
  for n: Nat
  for e: MNat.le(h, c)
  MNat.le(Res.reserved(reserve.pool(Res.reserve(Res.Pool{o, c, h}, n))), c)

# Releasing what a reserve took restores the pool exactly.
law reserve_release:
  for o: Nat
  for c: Nat
  for h: Nat
  for n: Nat
  {round_trip(Res.reserve(Res.Pool{o, c, h}, n)) == Res.Pool{o, c, h} : Res.Pool}

# A release of a grant of this pool, within what it holds, frees exactly its units.
law release_frees:
  for o: Nat
  for c: Nat
  for h: Nat
  for n: Nat
  for e: MNat.le(n, h)
  {release.view(Res.release(Res.Pool{o, c, h}, Res.Grant{o, n})) == (Res.Pool{o, c, Nat.sub(h, n)}, None{}) : Res.Pool & Maybe<&2, Held>}

# A grant of another pool changes nothing and comes back.
law release_foreign:
  for o: Nat
  for c: Nat
  for h: Nat
  for q: Nat
  for n: Nat
  for e: {Nat.is_eq(o, q) == False{} : Bool}
  {release.view(Res.release(Res.Pool{o, c, h}, Res.Grant{q, n})) == (Res.Pool{o, c, h}, Some{Held{q, n}}) : Res.Pool & Maybe<&2, Held>}

# A grant larger than the reserved units changes nothing and comes back.
law release_excess:
  for o: Nat
  for c: Nat
  for h: Nat
  for q: Nat
  for n: Nat
  for e: {Nat.is_le(n, h) == False{} : Bool}
  {release.view(Res.release(Res.Pool{o, c, h}, Res.Grant{q, n})) == (Res.Pool{o, c, h}, Some{Held{q, n}}) : Res.Pool & Maybe<&2, Held>}

law release_bounded:
  for o: Nat
  for c: Nat
  for h: Nat
  for q: Nat
  for n: Nat
  for e: MNat.le(h, c)
  MNat.le(Res.reserved(release.pool(Res.release(Res.Pool{o, c, h}, Res.Grant{q, n}))), c)

# A split that fits gives two grants of the same pool.
law split_parts:
  for o: Nat
  for a: Nat
  for n: Nat
  for e: MNat.le(n, a)
  {split.view(Res.split(Res.Grant{o, a}, n)) == [Held{o, n}, Held{o, Nat.sub(a, n)}] : List<&2, Held>}

# Two grants of one pool join into one grant of their sum.
law combine_joins:
  for o: Nat
  for a: Nat
  for b: Nat
  {combine.view(Res.combine(Res.Grant{o, a}, Res.Grant{o, b})) == [Held{o, Nat.add(a, b)}] : List<&2, Held>}

# Grants of two pools stay apart, unchanged.
law combine_apart:
  for o: Nat
  for a: Nat
  for q: Nat
  for b: Nat
  for e: {Nat.is_eq(o, q) == False{} : Bool}
  {combine.view(Res.combine(Res.Grant{o, a}, Res.Grant{q, b})) == [Held{o, a}, Held{q, b}] : List<&2, Held>}

