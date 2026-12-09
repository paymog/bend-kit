import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-scheduler@0.4.4.0/queue.bend as Q
import bend-kit-scheduler@0.4.4.0/queue_laws.bend as QL
import bend-kit-collections@0.1.6.0/heap.bend as H
import bend-kit-collections@0.1.6.0/LAWS.bend as CL
import bend-kit-resources@0.1.0.0/resources.bend as Res
import bend-kit-retry@0.3.0.0/retry.bend as Retry
import bend-kit-collections@0.1.6.0/omap.bend as O
import ./model.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./codec-proof.bend as Codec
import ./enqueue-proof.bend as Enqueue
import ./break-round-proof.bend as Break
import bend-kit-journal@0.4.0.3/pure.bend as Journal
import ../journal/hub-proof.bend as JournalHub
import ../journal/wire-prefix-model.bend as Prefix
import ../journal/wire-prefix-replay-proof.bend as PrefixReplay
import ../journal/wire-replay-proof.bend as Observation
import ../journal/wire-model.bend as WireModel
import ../journal/wire-proof.bend as Wire
import ../bytes/bytes.bend as LocalBytes

# Wire-representable operations: the numeric words fit, encoded payloads are
# canonical and bounded, and breaker targets are Unicode scalar strings.
type Rep<-A: Data, -penc: A -> Bytes.Bytes, +limit: Nat, +op: R.Op<A>> is Type:
  Fixed{range: Codec.fixed.rep(A, op)}
  Enqueued{d: Nat, x: A, op_is: {op == R.Enqueue{d, x} : R.Op<A>},
    range: Enqueue.Rep<d, penc(x), limit>}
  Breaking{key: String, state: Retry.State, op_is: {op == R.Break{key, state} : R.Op<A>},
    range: Break.Rep<key, state, limit>}

# Every representable operation survives the shipped journal codec.
law codec_round:
  for ~A: Data
  for ~penc: A -> Bytes.Bytes
  for ~pdec: Bytes.Bytes -> Maybe<&2, A>
  for +limit: Nat
  for fit: MNat.le(limit, L.pow2(32n))
  for +op: R.Op<A>
  for rep: Rep<A, penc, limit, op>
  for payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>}
  {R.decode(~A, ~pdec, R.encode(~A, ~penc, op)) == Some{op} : Maybe<&2, R.Op<A>>}

# ---- replay

def encode.all(~A: Data, ~X: Type, ~enc: R.Op<A> -> X, ops: List<&2, R.Op<A>>) -> List<&1, X>:
  match ops:
    case Nil{}:
      Nil{}
    case Con{op, rest}:
      Con{enc(op), encode.all(~A, ~X, ~enc, rest)}

# The state after the live runner applies ops to s, one at a time.
def live(~A: Data, ops: List<&2, R.Op<A>>, s: R.State<A>) -> R.State<A>:
  match ops:
    case Nil{}:
      s
    case Con{op, rest}:
      live(~A, rest, R.step(~A, s, op))

def rep.all(~A: Data, ~penc: A -> Bytes.Bytes, +limit: Nat, ops: List<&2, R.Op<A>>) -> Type:
  match ops:
    case Nil{}:
      Unit
    case Con{op, rest}:
      Rep<A, penc, limit, op> & rep.all(~A, ~penc, limit, rest)

def journal.records(~A: Data, ~penc: A -> Bytes.Bytes, ops: List<&2, R.Op<A>>) -> List<&1, Bytes.Bytes>:
  encode.all(~A, ~Bytes.Bytes, ~(op => R.encode(~A, ~penc, op)), ops)

def journal.step(~A: Data, ~pdec: Bytes.Bytes -> Maybe<&2, A>, s: Maybe<&2, R.State<A>>, b: Bytes.Bytes) -> Maybe<&2, R.State<A>>:
  R.replay.step(~A, ~pdec, s, b)

def journal.expected(~A: Data, p: Prefix.Prefix, ops: List<&2, R.Op<A>>, s: R.State<A>) -> Observation.Observation<Maybe<&2, R.State<A>>>:
  Prefix.Prefix{rs, tail, offset} = p
  Observation.At{Some{live(~A, List.take(&2, R.Op<A>, ops, List.length(&2, Prefix.Octets(), rs)), s)}, tail, Nat.add(0n, offset)}

# For a canonical byte cut in the journal's proved size range, open's
# byte reader applies exactly the complete ops, before orphan recovery.
law replay_bytes_prefix:
  for ~A: Data
  for ~penc: A -> Bytes.Bytes
  for ~pdec: Bytes.Bytes -> Maybe<&2, A>
  for ~payload: @x: A -> {pdec(penc(x)) == Some{x} : Maybe<&2, A>}
  for +max: U32
  for +len: U32
  for buf: Array<U32>
  for +ops: List<&2, R.Op<A>>
  for +s: R.State<A>
  for +limit: Nat
  for fits: MNat.le(limit, L.pow2(32n))
  for reps: rep.all(~A, ~penc, limit, ops)
  for canonical: {LocalBytes.canonical(LocalBytes.Bytes{len, buf}) == True{} : Bool}
  for bound: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit)
  for valid: Prefix.valid(journal.records(~A, ~penc, ops), limit)
  for sizes: PrefixReplay.Fits(max, Prefix.payloads(journal.records(~A, ~penc, ops)))
  for cut: MNat.le(U32.to_nat(len), WireModel.len(JournalHub.written(journal.records(~A, ~penc, ops))))
  for bytes: {WireModel.take(JournalHub.written(journal.records(~A, ~penc, ops)), U32.to_nat(len)) ==
    Wire.codes(Bytes.to_string(Bytes.Bytes{len, buf})) : Prefix.Octets()}
  {JournalHub.observation(Maybe<&2, R.State<A>>, Journal.replay.bytes(~Maybe<&2, R.State<A>>, ~journal.step(~A, ~pdec), max, Bytes.Bytes{len, buf}, Some{s})) ==
   journal.expected(~A, Prefix.expected(Prefix.payloads(journal.records(~A, ~penc, ops)), U32.to_nat(len)), ops, s) :
   Observation.Observation<Maybe<&2, R.State<A>>>}

# An admitted enqueue leaves its next counter within the persistence limit.
law counter_enqueue:
  for ~A: Data
  for s: R.State<A>
  for d: Nat
  for x: A
  for limit: Nat
  for allowed: {R.counter.allowed(A, R.Enqueue{d, x}, Q.next_id(A, R.queue(A, s)), limit) == True{} : Bool}
  MNat.le(Q.next_id(A, R.queue(A, R.step(~A, s, R.Enqueue{d, x}))), limit)

# open's fold: each record into the replayed state, as J.replay folds the committed records.
def replay.from(~A: Data, ~X: Type, ~dec: X -> Maybe<&2, R.Op<A>>, xs: List<&1, X>, acc: Maybe<&2, R.State<A>>) -> Maybe<&2, R.State<A>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      replay.from(~A, ~X, ~dec, rest, R.apply(~A, ~X, ~dec, acc, x))

# The state that open replays from the records of ops: the journal's committed records, in order.
def replayed(~A: Data, ~X: Type, ~enc: R.Op<A> -> X, ~dec: X -> Maybe<&2, R.Op<A>>, ops: List<&2, R.Op<A>>, s: R.State<A>) -> Maybe<&2, R.State<A>>:
  replay.from(~A, ~X, ~dec, encode.all(~A, ~X, ~enc, ops), Some{s})

# Replaying the records of any ops gives the state that applying them live gives, when every record decodes to its op.
law replay_live:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Op<A> -> X
  for ~dec: X -> Maybe<&2, R.Op<A>>
  for ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>}
  for ops: List<&2, R.Op<A>>
  for s: R.State<A>
  {replayed(~A, ~X, ~enc, ~dec, ops, s) == Some{live(~A, ops, s)} : Maybe<&2, R.State<A>>}

# Recovery after a crash keeps the first k records of the journal. Replaying them gives the live state after those k ops.
law replay_prefix:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Op<A> -> X
  for ~dec: X -> Maybe<&2, R.Op<A>>
  for ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>}
  for +ops: List<&2, R.Op<A>>
  for k: Nat
  for s: R.State<A>
  {replayed(~A, ~X, ~enc, ~dec, List.take(&2, R.Op<A>, ops, k), s) == Some{live(~A, List.take(&2, R.Op<A>, ops, k), s)} : Maybe<&2, R.State<A>>}

def breaker.wf(bs: R.Breakers()) -> Bool:
  CL.hmap_wf(~String, ~Retry.State, ~R.brk.hash, ~R.brk.eq, bs)

def breaker.untouched(-A: Data, op: R.Op<A>, k: String) -> Type:
  match op:
    case R.Break{j, b}:
      {j != k : String}
    case op:
      Unit

def breaker.untouched.all(-A: Data, ops: List<&2, R.Op<A>>, +k: String) -> Type:
  match ops:
    case Nil{}:
      Unit
    case Con{op, rest}:
      breaker.untouched(A, op, k) & breaker.untouched.all(A, rest, k)

def breaker.recovered(-A: Data, m: Maybe<&2, R.State<A>>, k: String) -> Maybe<&2, Retry.State>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      Some{R.brk.get(A, s, k)}

law replay_breaker:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Op<A> -> X
  for ~dec: X -> Maybe<&2, R.Op<A>>
  for ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>}
  for +s: R.State<A>
  for wf: {breaker.wf(R.breakers(A, s)) == True{} : Bool}
  for +k: String
  for +b: Retry.State
  for +ops: List<&2, R.Op<A>>
  for untouched: breaker.untouched.all(A, ops, k)
  {breaker.recovered(A, replayed(~A, ~X, ~enc, ~dec, R.Break{k, b} <> ops, s), k) == Some{b} : Maybe<&2, Retry.State>}

# ---- compaction

# open's fold: each record, a snapshot or an op, into the replayed state.
def restore.from(~A: Data, ~X: Type, ~dec: X -> Maybe<&2, R.Rec<A>>, xs: List<&1, X>, acc: Maybe<&2, R.State<A>>) -> Maybe<&2, R.State<A>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      restore.from(~A, ~X, ~dec, rest, R.load(~A, ~X, ~dec, acc, x))

def encode.ops(~A: Data, ~X: Type, ~enc: R.Rec<A> -> X, ops: List<&2, R.Op<A>>) -> List<&1, X>:
  match ops:
    case Nil{}:
      Nil{}
    case Con{op, rest}:
      Con{enc(R.Do{op}), encode.ops(~A, ~X, ~enc, rest)}

# The journal after compaction: the snapshot of the state that ops gave from s, then the records of the ops after it.
def compacted(~A: Data, ~X: Type, ~enc: R.Rec<A> -> X, ops: List<&2, R.Op<A>>, s: R.State<A>, more: List<&2, R.Op<A>>) -> List<&1, X>:
  Con{enc(R.Snap{live(~A, ops, s)}), encode.ops(~A, ~X, ~enc, more)}

# Replaying a snapshot of live(ops, s) and then more gives live(more, live(ops, s)), whatever state the replay starts from.
law replay_snapshot:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Rec<A> -> X
  for ~dec: X -> Maybe<&2, R.Rec<A>>
  for ~round: @r: R.Rec<A> -> {dec(enc(r)) == Some{r} : Maybe<&2, R.Rec<A>>}
  for +ops: List<&2, R.Op<A>>
  for +s: R.State<A>
  for more: List<&2, R.Op<A>>
  for t: R.State<A>
  {restore.from(~A, ~X, ~dec, compacted(~A, ~X, ~enc, ops, s, more), Some{t}) == Some{live(~A, more, live(~A, ops, s))} : Maybe<&2, R.State<A>>}

# ---- a finished ticket is never selected again

def selected(-A: Data, r: Q.State<A> & Maybe<&2, Q.Ticket<A>>) -> Maybe<&2, Q.Ticket<A>>:
  (q, t) = r
  t

# The ticket that a Select at now takes from s.
def next(~A: Data, now: Nat, s: R.State<A>) -> Maybe<&2, Q.Ticket<A>>:
  selected(A, Q.select(~A, now, R.queue(A, s)))

# Whether a ticket with id i is in heap h.
def has(-A: Data, h: H.Heap<Q.Ticket<A>>, +i: Nat) -> Bool:
  match h:
    case H.HLeaf{}:
      False{}
    case H.HNode{n, t, l, r}:
      Bool.or(Nat.is_eq(Q.id(A, t), i), Bool.or(has(A, l, i), has(A, r, i)))

# The dead-ticket trie is well formed, as collections defines it: R.new's is, and dead_wf shows that every op keeps it so.
def dead.wf(~A: Data, ds: R.Graves(A)) -> Bool:
  CL.hmap_wf(~Nat, ~R.Dead<A>, ~R.dead.hash, ~Nat.is_eq, ds)

# Ticket i was running in s when it completed: issued (below s's next id), not pending, and not dead.
# Complete then takes it from the running list, and any ops run after.
law complete_never_selected:
  for ~A: Data
  for +i: Nat
  for s: R.State<A>
  for fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s)))
  for idle: {has(A, Q.pending(A, R.queue(A, s)), i) == False{} : Bool}
  for alive: {R.dead.get(~A, R.dead(A, s), i) == None{} : Maybe<&2, R.Dead<A>>}
  for wf: {dead.wf(~A, R.dead(A, s)) == True{} : Bool}
  for ops: List<&2, R.Op<A>>
  for now: Nat
  for t: Q.Ticket<A>
  for e: {next(~A, now, live(~A, ops, R.step(~A, s, R.Complete{i}))) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {Nat.is_eq(Q.id(A, t), i) == False{} : Bool}

# Cancel takes ticket i from every registry, so it needs no hypothesis but issue and a well-formed trie.
law cancel_never_selected:
  for ~A: Data
  for +i: Nat
  for s: R.State<A>
  for fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s)))
  for wf: {dead.wf(~A, R.dead(A, s)) == True{} : Bool}
  for ops: List<&2, R.Op<A>>
  for now: Nat
  for t: Q.Ticket<A>
  for e: {next(~A, now, live(~A, ops, R.step(~A, s, R.Cancel{i}))) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {Nat.is_eq(Q.id(A, t), i) == False{} : Bool}

# The same after a crash: the state that open replays from the journal never selects a completed ticket.
law recovered_never_selected:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Op<A> -> X
  for ~dec: X -> Maybe<&2, R.Op<A>>
  for ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>}
  for +i: Nat
  for +s: R.State<A>
  for fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s)))
  for idle: {has(A, Q.pending(A, R.queue(A, s)), i) == False{} : Bool}
  for alive: {R.dead.get(~A, R.dead(A, s), i) == None{} : Maybe<&2, R.Dead<A>>}
  for wf: {dead.wf(~A, R.dead(A, s)) == True{} : Bool}
  for +ops: List<&2, R.Op<A>>
  for r: R.State<A>
  for back: {replayed(~A, ~X, ~enc, ~dec, ops, R.step(~A, s, R.Complete{i})) == Some{r} : Maybe<&2, R.State<A>>}
  for now: Nat
  for t: Q.Ticket<A>
  for e: {next(~A, now, r) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {Nat.is_eq(Q.id(A, t), i) == False{} : Bool}

# Whether op revives ticket i.
def revived(-A: Data, op: R.Op<A>, +i: Nat) -> Bool:
  match op:
    case R.Revive{j, d}:
      Nat.is_eq(j, i)
    case _:
      False{}

# Whether some op in ops revives ticket i.
def revives(-A: Data, ops: List<&2, R.Op<A>>, +i: Nat) -> Bool:
  match ops:
    case Nil{}:
      False{}
    case Con{+op, rest}:
      Bool.or(revived(A, op, i), revives(A, rest, i))

# Ticket i was running in s when retry gave up on it. It stays dead, and no Select takes it, until a Revive of i.
law dead_never_selected:
  for ~A: Data
  for +i: Nat
  for s: R.State<A>
  for fresh: MNat.lt(i, Q.next_id(A, R.queue(A, s)))
  for idle: {has(A, Q.pending(A, R.queue(A, s)), i) == False{} : Bool}
  for w: R.Why
  for at: Nat
  for ops: List<&2, R.Op<A>>
  for kept: {revives(A, ops, i) == False{} : Bool}
  for now: Nat
  for t: Q.Ticket<A>
  for e: {next(~A, now, live(~A, ops, R.step(~A, s, R.Abandon{i, w, at}))) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {Nat.is_eq(Q.id(A, t), i) == False{} : Bool}

def revive.post(~A: Data, +s: R.State<A>, h: H.Heap<Q.Ticket<A>>, +i: Nat, d: Nat, x: A) -> Data:
  QL.Both<
    {Q.pending(A, R.queue(A, s)) == H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, h) : H.Heap<Q.Ticket<A>>},
    {R.dead.get(~A, R.dead(A, s), i) == None{} : Maybe<&2, R.Dead<A>>}>

# Abandon keeps the running payload; Revive puts it back at the requested deadline and removes its grave.
law revive_pending:
  for ~A: Data
  for +s: R.State<A>
  for +i: Nat
  for +old: Nat
  for +x: A
  for running: {Q.find.list(A, Q.running(A, R.queue(A, s)), i) == Some{Q.Ticket{i, old, x}} : Maybe<&2, Q.Ticket<A>>}
  for +wf: {dead.wf(~A, R.dead(A, s)) == True{} : Bool}
  for +w: R.Why
  for +at: Nat
  for +d: Nat
  revive.post(~A, R.step(~A, R.step(~A, s, R.Abandon{i, w, at}), R.Revive{i, d}), Q.pending(A, R.queue(A, s)), i, d, x)

# A successful revive replaces any earlier retry entry with zero failures and the new start deadline.
law revive_budget:
  for ~A: Data
  for +s: R.State<A>
  for +i: Nat
  for +d: Nat
  for dead: R.Dead<A>
  for found: {R.dead.get(~A, R.dead(A, s), i) == Some{dead} : Maybe<&2, R.Dead<A>>}
  {R.tries(A, R.step(~A, s, R.Revive{i, d})) == O.OMap.put(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s), i, R.Try{0n, d}) : R.Tries()}

def budget.recovered(-A: Data, m: Maybe<&2, R.State<A>>) -> Maybe<&2, R.Tries()>:
  match m:
    case None{}:
      None{}
    case Some{s}:
      Some{R.tries(A, s)}

law replay_revive_budget:
  for ~A: Data
  for ~X: Type
  for ~enc: R.Op<A> -> X
  for ~dec: X -> Maybe<&2, R.Op<A>>
  for ~round: @op: R.Op<A> -> {dec(enc(op)) == Some{op} : Maybe<&2, R.Op<A>>}
  for +s: R.State<A>
  for +i: Nat
  for +d: Nat
  for dead: R.Dead<A>
  for found: {R.dead.get(~A, R.dead(A, s), i) == Some{dead} : Maybe<&2, R.Dead<A>>}
  {budget.recovered(A, replayed(~A, ~X, ~enc, ~dec, [R.Revive{i, d}], s)) == Some{O.OMap.put(~Nat, ~R.Try, ~Nat.cmp, R.tries(A, s), i, R.Try{0n, d})} : Maybe<&2, R.Tries()>}


# Every op keeps the dead-ticket trie well formed.
law dead_wf:
  for ~A: Data
  for s: R.State<A>
  for wf: {dead.wf(~A, R.dead(A, s)) == True{} : Bool}
  for op: R.Op<A>
  {dead.wf(~A, R.dead(A, R.step(~A, s, op))) == True{} : Bool}

# ---- the pool bounds the attempts

def pick.pool(-A: Data, k: R.Pick<A>) -> Res.Pool:
  match k:
    case R.Picked{p, t, g}:
      p
    case R.Idle{p}:
      p

# The units held after a pick that started from h: one more for a Picked ticket, none for Idle.
def pick.held(-A: Data, k: R.Pick<A>, h: Nat) -> Nat:
  match k:
    case R.Picked{p, t, g}:
      Nat.add(h, 1n)
    case R.Idle{p}:
      h

def release.pool(r: Res.Release) -> Res.Pool:
  R.loop.release(r)

# The pool after the picked ticket's grant goes back.
def pick.round(-A: Data, k: R.Pick<A>) -> Res.Pool:
  match k:
    case R.Picked{p, t, g}:
      release.pool(Res.release(p, g))
    case R.Idle{p}:
      p

# Each attempt holds exactly one unit of the pool.
law pick_holds_one:
  for ~A: Data
  for o: Nat
  for c: Nat
  for +h: Nat
  for +s: R.State<A>
  for +now: Nat
  {Res.reserved(pick.pool(A, R.pick(~A, Res.Pool{o, c, h}, s, now))) == pick.held(A, R.pick(~A, Res.Pool{o, c, h}, s, now), h) : Nat}

# The attempts that hold units never exceed the capacity.
law pick_bounded:
  for ~A: Data
  for o: Nat
  for c: Nat
  for h: Nat
  for e: MNat.le(h, c)
  for s: R.State<A>
  for now: Nat
  MNat.le(Res.reserved(pick.pool(A, R.pick(~A, Res.Pool{o, c, h}, s, now))), c)

# The grant of an attempt goes back once, and the pool is then as it was.
law pick_release:
  for ~A: Data
  for o: Nat
  for c: Nat
  for h: Nat
  for s: R.State<A>
  for now: Nat
  {pick.round(A, R.pick(~A, Res.Pool{o, c, h}, s, now)) == Res.Pool{o, c, h} : Res.Pool}

# The pool bound holds after every prefix, for arbitrary claim, cancel, finish, and retry orders.
law loop_capacity:
  for ~A: Data
  for es: List<&2, R.LoopEvent>
  for s: R.Loop<A>
  for bound: MNat.le(Res.reserved(R.loop.pool(A, s)), Res.capacity(R.loop.pool(A, s)))
  MNat.le(Res.reserved(R.loop.pool(A, R.loop.fold(~A, es, s))), Res.capacity(R.loop.pool(A, R.loop.fold(~A, es, s))))

law loop_capacity_stable:
  for ~A: Data
  for es: List<&2, R.LoopEvent>
  for s: R.Loop<A>
  {Res.capacity(R.loop.pool(A, R.loop.fold(~A, es, s))) == Res.capacity(R.loop.pool(A, s)) : Nat}

type Choice<-A: Data, -B: Data> is Data:
  Skip{proof: A}
  Keep{proof: B}

def flights.cover(-A: Data, fs: List<&2, Q.Ticket<A>>, rs: List<&2, Q.Ticket<A>>) -> Data:
  match fs rs:
    case Nil{} Nil{}:
      Unit
    case Nil{} Con{r, rest}:
      Empty
    case Con{t, fs} Nil{}:
      Unit
    case Con{+t, +fs} Con{+r, +rs}:
      Choice<flights.cover(A, fs, Con{r, rs}), QL.Both<{t == r : Q.Ticket<A>}, flights.cover(A, fs, rs)>>

# The running queue is a subsequence of flights; cancellation leaves the flight live.
law loop_flights:
  for ~A: Data
  for es: List<&2, R.LoopEvent>
  for s: R.Loop<A>
  for same: flights.cover(A, R.loop.flights(A, s), Q.running(A, R.queue(A, R.loop.state(A, s))))
  flights.cover(A, R.loop.flights(A, R.loop.fold(~A, es, s)), Q.running(A, R.queue(A, R.loop.state(A, R.loop.fold(~A, es, s)))))

# A matching finish gives back one unit; a repeated finish gives back none.
law loop_finish_releases:
  for ~A: Data
  for +i: Nat
  for o: Nat
  for c: Nat
  for h: Nat
  for s: R.State<A>
  for fs: List<&2, Q.Ticket<A>>
  for t: Q.Ticket<A>
  for found: {Q.find.list(A, fs, i) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {R.loop.pool(A, R.loop.step(~A, R.Finish{i}, R.Loop{Res.Pool{o, c, 1n+h}, s, fs})) == Res.Pool{o, c, h} : Res.Pool}

law loop_finish_once:
  for ~A: Data
  for +i: Nat
  for s: R.Loop<A>
  {R.loop.step(~A, R.Finish{i}, R.loop.step(~A, R.Finish{i}, s)) == R.loop.step(~A, R.Finish{i}, s) : R.Loop<A>}

law loop_retry_settles:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for +o: Nat
  for c: Nat
  for h: Nat
  for s: R.State<A>
  for +fs: List<&2, Q.Ticket<A>>
  for t: Q.Ticket<A>
  for found: {Q.find.list(A, fs, i) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {R.loop.step(~A, R.RetrySettle{i, d}, R.Loop{Res.Pool{o, c, h}, s, fs}) ==
   R.Loop{R.loop.release(Res.release(Res.Pool{o, c, h}, Res.Grant{o, 1n})), R.step(~A, s, R.Requeue{i, d}), Q.remove.list(A, fs, i)} : R.Loop<A>}

law loop_retry_pending:
  for ~A: Data
  for +i: Nat
  for +d: Nat
  for old: Nat
  for +x: A
  for +n: Nat
  for +heap: H.Heap<Q.Ticket<A>>
  for +rs: List<&2, Q.Ticket<A>>
  for ts: R.Tries()
  for ds: R.Graves(A)
  for bs: R.Breakers()
  for o: Nat
  for c: Nat
  for h: Nat
  for fs: List<&2, Q.Ticket<A>>
  for t: Q.Ticket<A>
  for found: {Q.find.list(A, fs, i) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {R.queue(A, R.loop.state(A, R.loop.step(~A, R.RetrySettle{i, d},
     R.Loop{Res.Pool{o, c, h}, R.State{Q.State{n, heap, Q.Ticket{i, old, x} <> rs}, ts, ds, bs}, fs}))) ==
   Q.State{n, H.Heap.push(~Q.Ticket<A>, ~(a => b => Q.le(A, a, b)), Q.Ticket{i, d, x}, heap),
     Q.remove.list(A, Q.Ticket{i, old, x} <> rs, i)} : Q.State<A>}

law loop_retry_releases:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for o: Nat
  for c: Nat
  for h: Nat
  for s: R.State<A>
  for fs: List<&2, Q.Ticket<A>>
  for t: Q.Ticket<A>
  for found: {Q.find.list(A, fs, i) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {R.loop.pool(A, R.loop.step(~A, R.RetrySettle{i, d}, R.Loop{Res.Pool{o, c, 1n+h}, s, fs})) == Res.Pool{o, c, h} : Res.Pool}

law loop_retry_absent:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for +s: R.Loop<A>
  QL.absent.list(A, R.loop.flights(A, R.loop.step(~A, R.RetrySettle{i, d}, s)), i)

law loop_retry_once:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for next: Nat
  for +s: R.Loop<A>
  {R.loop.step(~A, R.RetrySettle{i, next}, R.loop.step(~A, R.RetrySettle{i, d}, s)) ==
   R.loop.step(~A, R.RetrySettle{i, d}, s) : R.Loop<A>}

law loop_retry_finish_once:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for +s: R.Loop<A>
  {R.loop.step(~A, R.Finish{i}, R.loop.step(~A, R.RetrySettle{i, d}, s)) ==
   R.loop.step(~A, R.RetrySettle{i, d}, s) : R.Loop<A>}

law loop_finish_retry_once:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for +s: R.Loop<A>
  {R.loop.step(~A, R.RetrySettle{i, d}, R.loop.step(~A, R.Finish{i}, s)) ==
   R.loop.step(~A, R.Finish{i}, s) : R.Loop<A>}

law loop_cancel_retry_queue:
  for ~A: Data
  for +i: Nat
  for d: Nat
  for +s: R.Loop<A>
  {R.queue(A, R.loop.state(A, R.loop.step(~A, R.RetrySettle{i, d}, R.loop.step(~A, R.CancelFlight{i}, s)))) ==
   R.queue(A, R.loop.state(A, R.loop.step(~A, R.CancelFlight{i}, s))) : Q.State<A>}

# ---- a failed attempt waits retry's wait

# A requeued ticket's deadline is now plus the wait that retry.plan gives.
law requeue_wait:
  for -A: Data
  for o: Retry.Outcome
  for p: Retry.Policy
  for b: Retry.Budget
  for +id: Nat
  for +n: Nat
  for +now: Nat
  for +r: Nat
  for w: Nat
  for e: {Retry.plan(o, p, b, n, now, r) == Retry.PlanWait{w} : Retry.Plan}
  {R.after(A, o, p, b, id, n, now, r) == R.Requeue{id, Nat.add(now, w)} : R.Op<A>}

# When retry.plan stops a transient failure, its ticket is dead: spent when no attempt is left, else late.
law transient_abandon:
  for -A: Data
  for a: Maybe<&2, Nat>
  for p: Retry.Policy
  for b: Retry.Budget
  for +id: Nat
  for +n: Nat
  for +now: Nat
  for +r: Nat
  for e: {Retry.plan(Retry.Transient{a}, p, b, n, now, r) == Retry.PlanStop{} : Retry.Plan}
  {R.after(A, Retry.Transient{a}, p, b, id, n, now, r) == R.Abandon{id, R.gave(b), now} : R.Op<A>}

law loop_cancel_finish_releases:
  for ~A: Data
  for +i: Nat
  for o: Nat
  for c: Nat
  for h: Nat
  for s: R.State<A>
  for fs: List<&2, Q.Ticket<A>>
  for t: Q.Ticket<A>
  for found: {Q.find.list(A, fs, i) == Some{t} : Maybe<&2, Q.Ticket<A>>}
  {R.loop.pool(A, R.loop.step(~A, R.Finish{i}, R.loop.step(~A, R.CancelFlight{i}, R.Loop{Res.Pool{o, c, 1n+h}, s, fs}))) == Res.Pool{o, c, h} : Res.Pool}
