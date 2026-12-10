import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-entry-proof.bend as Entry
import ./capture-cache-round-proof.bend as Round
import ./capture-cold-round-proof.bend as Cold
import ./capture-idle-cache-proof.bend as Idle
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-round-answer-proof.bend as Answer
import ./pike-skip-proof.bend as Pike
import ./capture-idle-step-proof.bend as Loop
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-terminal-proof.bend as Term
import ./capture-cold-resume-proof.bend as Snap
import ./capture-replay-offset-proof.bend as Replay
import ./dfa-learn-proof.bend as Key
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N
import ./capture-proof.bend as Cap
import bend-mathlib@0.8.0.0/bool.bend as B

# Discharge the impossible zero-fuel case and the real cached EOF branch.
def zero(+fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -q: R.Qst, +flag: Bool,
    cursor: Induct.Cursor(0n, Loop.source(fix), s, p, i, dc)) ->
    {Loop.iterate(0n, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, st) : Input.Answer()}:
  (budget, _) = cursor
  Empty.absurd({Loop.iterate(0n, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, st) : Input.Answer()}, B.false_ne_true()(budget))

def eof(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +p: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    cursor: Induct.Cursor(1n+f, Loop.source(fix), SNil{}, p, i, dc),
    loaded: Entry.loaded(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), ar, q, room)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, SNil{}, p, st) : Input.Answer()}:
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  (_, (_, (_, (_, atEnd)))) = cursor
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  %Equal.sym(R.Dc, dc, R.DEnd{}, atEnd) :
    {Loop.iterate(1n+f, k, Term.qa(k, snap, ix, row, i, _, q, flag)) == Loop.model(k, SNil{}, p, st) : Input.Answer()}
  Term.eof(f, k, snap, ix, row, i, flag, p, st, st, ar, q, room, loaded, {==})

def done(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +i: U32, +p: U32, +dc: R.Dc, +s: String, +caps: List<&2, Maybe<&2, U32>>, -ar: R.Ar, -q: R.Qst, +room: Nat, +flag: Bool,
    loaded: Entry.loaded(Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, R.Vm{Nil{}, Some{caps}}), ar, q, room)) ->
    {Loop.iterate(1n+f, fix, Term.qa(fix, snap, ix, row, i, dc, q, flag)) == Loop.model(fix, s, p, R.Vm{Nil{}, Some{caps}}) : Input.Answer()}:
  Loop.Fixed{+src, Cache.Machine{+prog, +fuel, +slots, +any}, +init, +start, +lead, +asc, +cap, +depth} = fix
  (status, _) = loaded
  +k = {Loop.Fixed{src, Cache.Machine{prog, fuel, slots, any}, init, start, lead, asc, cap, depth} : Loop.Fixed}
  +st = {R.Vm{Nil{}, Some{caps}} : R.Vm}
  %Equal.sym(R.Qst, q, R.QDone{Cap.offsets(Loop.whole(k), caps)}, status) :
    {Loop.iterate(1n+f, k, Term.qa(k, snap, ix, row, i, dc, _, flag)) == Loop.model(k, s, p, st) : Input.Answer()}
  Term.done(f, k, snap, ix, row, i, dc, flag, s, p, caps, st, {==})

def named.key(+source: R.Sk, +mapped: R.Sk, +stored: R.Sk, +row: U32, +n: U32,
    map: {mapped == source : R.Sk}, live: N.lt(U32.to_nat(row), U32.to_nat(n)) & {mapped == stored : R.Sk}) ->
    N.lt(U32.to_nat(row), U32.to_nat(n)) & {source == stored : R.Sk}:
  (bound, exact) = live
  (bound, Equal.trans(R.Sk, source, mapped, stored, Equal.sym(R.Sk, mapped, source, map), exact))

def named(st: R.Vm, +whole: String, +snap: Cache.Snapshot, +row: U32, +cap: U32,
    active: {U32.is_lt(row, cap) == True{} : Bool}, max: N.le(U32.to_nat(cap), U32.to_nat(R.seed.id())),
    cell: Key.LiveCell(U32.is_ne(row, R.seed.id()), Snap.rows(snap), U32.to_nat(Snap.count(snap)),
      R.vm.key(Cap.vm.state(Cap.Utf8Offsets{whole}, st)), row)) -> Induct.Named(st, snap, row):
  match st:
    case R.Vm{Nil{}, _}:
      Unit{}
    case R.Vm{Con{+h, +t}, +best}:
      +vm = {R.Vm{h <> t, best} : R.Vm}
      +key = R.vm.key(Cap.vm.state(Cap.Utf8Offsets{whole}, vm))
      named.key(R.vm.key(vm), key, T.read(R.Sk, Snap.rows(snap), row), row, Snap.count(snap), Replay.key(whole, vm),
        Term.row.cert(Snap.rows(snap), Snap.count(snap), row, cap, key, active, max, cell))

def plain(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, +flag: Bool,
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc), pike: Input.Goal(f, Loop.source(fix), Loop.runner(fix))) ->
    {Loop.iterate(f, fix, Term.qa(fix, snap, ix, row, i, dc, R.QPlain{Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st)}, flag)) ==
      Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{Input.Source{+whole, +len, +limit}, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  (budget, (scalars, (at, (read, aligned)))) = cursor
  +k = {Loop.Fixed{Input.Source{whole, len, limit}, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  Term.plain(f, k, snap, ix, row, i, dc, flag, s, p, st, st, budget, scalars, at, read, aligned, {==}, pike)

def reference(+f: Nat, +fix: Loop.Fixed, -qa: R.Qa, +s: String, +p: U32, +st: R.Vm, +ref: R.Vm,
    same: {Pike.observed(st, Loop.runner(fix), String.get(s, 0n)) == Pike.observed(ref, Loop.runner(fix), String.get(s, 0n)) : R.Sc},
    done: {Loop.iterate(f, fix, qa) == Loop.model(fix, s, p, st) : Input.Answer()}) ->
    {Loop.iterate(f, fix, qa) == Loop.model(fix, s, p, ref) : Input.Answer()}:
  +r = Loop.runner(fix)
  Equal.trans(Input.Answer(), Loop.iterate(f, fix, qa), Loop.model(fix, s, p, st), Loop.model(fix, s, p, ref), done,
    Equal.cong(Answer.Answer(), Input.Answer(), Input.output(Loop.whole(fix)), Pike.ref(s, r, p, st), Pike.ref(s, r, p, ref),
      Answer.congruent(s, r, p, st, ref, same)))

def cached(+f: Nat, +fix: Loop.Fixed, +snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +s: String, +p: U32, +i: U32, +dc: R.Dc, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, +spin: Bool,
    cursor: Induct.Cursor(f, Loop.source(fix), s, p, i, dc),
    buffers: Cold.ready(ar, q, Cap.vm.state(Cap.Utf8Offsets{Loop.whole(fix)}, st), room, hist, Live.Engine(fix)),
    active: Idle.Active(Warm.start(fix), q), ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    known: Induct.Named(st, snap, row), below: Induct.Goal(f, fix)) ->
    {Loop.iterate(f, fix, Term.qa(fix, snap, ix, row, i, dc, q, spin)) == Loop.model(fix, s, p, st) : Input.Answer()}:
  below(snap, hist, ix, row, s, p, i, dc, st, ar, q, room, spin, cursor, (ready, (buffers, (active, known))))
