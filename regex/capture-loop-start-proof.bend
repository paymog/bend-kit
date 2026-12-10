import Base
import ./regex.bend as R
import ./capture-cache-round-proof.bend as Round
import ./capture-cold-round-proof.bend as Cold
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-exit-proof.bend as Exit
import ./capture-first-proof.bend as First
import ./capture-frontier-proof.bend as Frontier
import ./capture-idle-cache-proof.bend as Idle
import ./capture-intern-proof.bend as Intern
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def depth(+small: Bool, +wide: Bool) -> Nat:
  Bool.pick(Nat, small, 3n, Bool.pick(Nat, wide, 11n, 8n))

def table.depth(+small: Bool, +wide: Bool) -> Nat:
  Bool.pick(Nat, small, 10n, Bool.pick(Nat, wide, 18n, 15n))

def capacity(+small: Bool, +wide: Bool) -> U32:
  Bool.pick(U32, small, 8, Bool.pick(U32, wide, 2048, 256))

def Layout(+d: Nat, +t: Nat, +cap: U32) -> Data:
  +Sigma<{t == Nat.add(d, 7n) : Nat}, _ => +Sigma<N.lt(Nat.add(d, 7n), 32n), _ =>
    +Sigma<N.le(U32.to_nat(cap), L.pow2(d)), _ => {U32.is_lt(0, cap) == True{} : Bool}>>>

def layout(small: Bool, wide: Bool) -> Layout(depth(small, wide), table.depth(small, wide), capacity(small, wide)):
  match small wide:
    case True{} _:
      ({==}, ({==}, ({==}, {==})))
    case False{} True{}:
      ({==}, ({==}, ({==}, {==})))
    case False{} False{}:
      ({==}, ({==}, ({==}, {==})))

def empty(+d: Nat) -> Cache.Snapshot:
  Cache.Snapshot{A.fill(R.Sk, d, R.Sk{Nil{}, False{}}), A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), 0}

def prepared(+d: Nat, +cap: U32, +env: Cache.Machine, -a: Array<U32>, +i: U32, +dc: R.Dc, +st: R.Vm,
    dep: N.lt(d, 32n), fit: N.le(U32.to_nat(cap), L.pow2(d))) ->
    Intern.EntryAt(empty(d), Cache.Cold{}, d, cap, env, R.intern(R.TTip{}, 0, cap, R.vm.key(st)),
      R.rq.of(R.Rb{a, i, dc, st}, Array.new(R.Tr, Nat.add(d, 7n), R.TrNo{}), R.TTip{}, 0, cap), a, i, dc, st):
  %A.fill.bridge(R.Tr, Nat.add(d, 7n), R.TrNo{}) :
    Intern.EntryAt(empty(d), Cache.Cold{}, d, cap, env, R.intern(R.TTip{}, 0, cap, R.vm.key(st)), R.rq.of(R.Rb{a, i, dc, st}, _, R.TTip{}, 0, cap), a, i, dc, st)
  Intern.entry(A.fill(R.Sk, d, R.Sk{Nil{}, False{}}), A.fill(R.Tr, Nat.add(d, 7n), R.TrNo{}), 0, Cache.Cold{}, d, cap, env, R.TTip{},
    a, i, dc, st, dep, fit, Round.empty(d, cap, env))

def prepared.at(+d: Nat, +tab: Nat, +cap: U32, +env: Cache.Machine, -a: Array<U32>, +i: U32, +dc: R.Dc, +st: R.Vm,
    dep: N.lt(d, 32n), fit: N.le(U32.to_nat(cap), L.pow2(d)), same: {tab == Nat.add(d, 7n) : Nat}) ->
    Intern.EntryAt(empty(d), Cache.Cold{}, d, cap, env, R.intern(R.TTip{}, 0, cap, R.vm.key(st)),
      R.rq.of(R.Rb{a, i, dc, st}, Array.new(R.Tr, tab, R.TrNo{}), R.TTip{}, 0, cap), a, i, dc, st):
  %Equal.sym(Nat, tab, Nat.add(d, 7n), same) :
    Intern.EntryAt(empty(d), Cache.Cold{}, d, cap, env, R.intern(R.TTip{}, 0, cap, R.vm.key(st)),
      R.rq.of(R.Rb{a, i, dc, st}, Array.new(R.Tr, _, R.TrNo{}), R.TTip{}, 0, cap), a, i, dc, st)
  prepared(d, cap, env, a, i, dc, st, dep, fit)

def machine(env: Cache.Machine, input: Array<U32> & R.Dc, +from: U32, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +t: Nat, +cap: U32) -> R.Rq:
  Cache.Machine{prog, fuel, _, _} = env
  R.rq.of(R.rb.seed(input, from, prog, fuel, init, start), Array.new(R.Tr, t, R.TrNo{}), R.TTip{}, 0, cap)

def start(+len: U32, +from: U32, buf: Array<U32>, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +ls: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Cache.Machine{prog, fuel, slots, any} = env
  R.exec.bytes.go.if(True{}, len, from, buf, prog, fuel, init, ls, asc, any, slots)

def start.run(+len: U32, +from: U32, buf: Array<U32>, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +ls: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) -> Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>:
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +small = U32.is_lt(len, 4096)
  +wide = Nat.is_ge(fuel, 300n)
  +cap = capacity(small, wide)
  +e = {Cache.Machine{prog, fuel, slots, any} : Cache.Machine}
  Exit.run(Nat.add(U32.to_nat((len - from : U32)), 2n),
    R.qa.seed(machine(e, R.dec(buf, len, from), from, init, ls, table.depth(small, wide), cap), init), len, e, init, ls, asc, cap)

def drive(+len: U32, +from: U32, -buf: Array<U32>, env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +ls: Maybe<&2, List<&2, R.Inst>>, +asc: Maybe<&2, R.Asc>) ->
    {start.run(len, from, buf, env, init, ls, asc) ==
      start(len, from, buf, env, init, ls, asc) :
      Array<U32> & Maybe<&2, List<&2, Maybe<&2, U32>>>}:
  Cache.Machine{_, _, _, _} = env
  {==}

def state(r: R.Rb, +tab: Nat, +cap: U32) -> R.Rq:
  R.rq.of(r, Array.new(R.Tr, tab, R.TrNo{}), R.TTip{}, 0, cap)

# Both empty tables and the first interned key are certified at entry;
# the active capture arrays are reserved from the actual seeded frontier.
def Initial(r: R.Rb, +d: Nat, +tab: Nat, +cap: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>) -> Type:
  R.Rb{a, +i, +dc, +st} = r
  -rq = state(R.Rb{a, i, dc, st}, tab, cap)
  -ar = R.ar.new(st, init)
  -q = Entry.status(R.qa.seed(rq, init))
  Intern.EntryAt(empty(d), Cache.Cold{}, d, cap, env, R.intern(R.TTip{}, 0, cap, R.vm.key(st)), rq, a, i, dc, st) &
    Cold.ready(ar, q, st, L.pow2(2n), Cache.Grew{Cache.Cold{}, empty(d)}, env) & Idle.Active(start, q)

def status(ik: R.Ik, -a: Array<U32>, -t: Array<R.Tr>, +i: U32, +dc: R.Dc, +st: R.Vm, +init: List<&2, Maybe<&2, U32>>) ->
    {Entry.status(R.qa.seed(R.rq.ik(ik, a, t, i, dc, st), init)) == R.qa.status(R.ar.new(st, init)) : R.Qst}:
  R.Ik{_, _, _} = ik
  {==}

def attached(+st: R.Vm, -ar: R.Ar, -q: R.Qst, -q0: R.Qst, +start: Maybe<&2, List<&2, R.Inst>>, +hist: Cache.History, +env: Cache.Machine,
    stable: {q == q0 : R.Qst}, ready: Cold.ready(ar, q0, st, L.pow2(2n), hist, env) & Idle.Active(start, q0)) ->
    Cold.ready(ar, q, st, L.pow2(2n), hist, env) & Idle.Active(start, q):
  %Equal.sym(R.Qst, q, q0, stable) : Cold.ready(ar, _, st, L.pow2(2n), hist, env) & Idle.Active(start, _)
  ready

def loaded(+d: Nat, +tab: Nat, +cap: U32, +env: Cache.Machine, +init: List<&2, Maybe<&2, U32>>, +start: Maybe<&2, List<&2, R.Inst>>,
    r: R.Rb, layout: Layout(d, tab, cap), +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    fit: N.lt(Frontier.count(Frontier.state(r)), lim), width: Idle.Width(start, Frontier.state(r))) ->
    Initial(r, d, tab, cap, env, init, start):
  R.Rb{a, +i, +dc, +st} = r
  (+same, (dt, (fits, _))) = layout
  +part = N.lt_of_le_of_lt(d, Nat.add(d, 7n), 32n, N.le_add_right(d, 7n), dt)
  -t = Array.new(R.Tr, tab, R.TrNo{})
  +ik = R.intern(R.TTip{}, 0, cap, R.vm.key(st))
  -rq = R.rq.ik(ik, a, t, i, dc, st)
  -ar = R.ar.new(st, init)
  +stable = status(ik, a, t, i, dc, st, init)
  +hist = {Cache.Grew{Cache.Cold{}, empty(d)} : Cache.History}
  (prepared.at(d, tab, cap, env, a, i, dc, st, part, fits, same),
    attached(st, ar, Entry.status(R.qa.seed(rq, init)), R.qa.status(ar), start, hist, env, stable,
      Idle.restored(st, ar, R.qa.status(ar), start, hist, env, L.pow2(2n), width, Unit{}, Entry.new(st, init, lim, eq, fit))))

def width(start: Maybe<&2, List<&2, R.Inst>>, +prog: R.Trie<R.Inst>, +fuel: Nat, +init: List<&2, Maybe<&2, U32>>,
    +i: U32, +prev: Maybe<&2, Char>, +next: Maybe<&2, Char>, first: Idle.FirstSet(start, prog, fuel)) ->
    Idle.Width(start, R.run.close(R.Sc{Nil{}, None{}, False{}}, prog, fuel, init, start, i, prev, next)):
  match start:
    case None{}:
      Unit{}
    case Some{+sets}:
      First.seed.width(R.seed.skip(Nil{}, None{}, Some{sets}, next), prog, fuel, i, prev, next, init, sets, first)

def read.prior(prior: Array<U32> & Maybe<&2, Char>, env: Cache.Machine, +i: U32, +dc: R.Dc, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +d: Nat, +tab: Nat, +cap: U32, dims: Layout(d, tab, cap),
    +lim: Nat, eq: {lim == L.pow2(31n) : Nat}, bound: N.lt(Cold.fuel(env), lim), first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env))) ->
    Initial(R.rb.seed.at(prior, i, dc, Cold.program(env), Cold.fuel(env), init, start), d, tab, cap, env, init, start):
  (a, +prev) = prior
  Cache.Machine{+prog, +fuel, +slots, +any} = env
  +next = R.Dc.char(dc)
  +initial = {R.Sc{Nil{}, None{}, False{}} : R.Sc}
  +st = R.run.close(initial, prog, fuel, init, start, i, prev, next)
  +fit = N.lt_of_le_of_lt(Frontier.count(st), fuel, lim, Frontier.reopened(initial, prog, fuel, init, start, i, prev, next), bound)
  loaded(d, tab, cap, Cache.Machine{prog, fuel, slots, any}, init, start, R.Rb{a, i, dc, st}, dims, lim, eq, fit,
    width(start, prog, fuel, init, i, prev, next, first))

def initialized(input: Array<U32> & R.Dc, +env: Cache.Machine, +len: U32, +i: U32, +init: List<&2, Maybe<&2, U32>>,
    +start: Maybe<&2, List<&2, R.Inst>>, +lim: Nat, eq: {lim == L.pow2(31n) : Nat},
    bound: N.lt(Cold.fuel(env), lim), first: Idle.FirstSet(start, Cold.program(env), Cold.fuel(env))) ->
    Initial(R.rb.seed(input, i, Cold.program(env), Cold.fuel(env), init, start), depth(U32.is_lt(len, 4096), Nat.is_ge(Cold.fuel(env), 300n)),
      table.depth(U32.is_lt(len, 4096), Nat.is_ge(Cold.fuel(env), 300n)), capacity(U32.is_lt(len, 4096), Nat.is_ge(Cold.fuel(env), 300n)), env, init, start):
  (a, dc) = input
  +small = U32.is_lt(len, 4096)
  +wide = Nat.is_ge(Cold.fuel(env), 300n)
  read.prior(R.prev.at(a, i), env, i, dc, init, start, depth(small, wide), table.depth(small, wide), capacity(small, wide),
    layout(small, wide), lim, eq, bound, first)
