import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-round-proof.bend as Round
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-cold-resume-proof.bend as Snap
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-dispatch-proof.bend as Dispatch
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-resume-proof.bend as Resume
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def after(+f: Nat, +fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    -ar: R.Ar, +st: R.Vm, +room: Nat,
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffer: Cold.ready(ar, R.QLive{ar}, Resume.mapped(fix, st), room, hist, Live.Engine(fix)),
    active: Idle.Active(Warm.start(fix), R.QLive{ar}), named: Induct.Named(st, snap, row), goal: Induct.Goal(f, fix),
    +s: String, +p: U32, +i: U32, +dc: R.Dc, budget: N.le(1n+String.length(s), f), valid: S.scalars(s),
    at: Input.At(Loop.whole(fix), s, p, i), read: Input.Read(Loop.source(fix), i, dc), cur: Input.Aligned(Loop.source(fix), s, p, i, dc)) ->
    {Loop.iterate(f, fix, Live.live(fix, Snap.table(snap), ix, Snap.count(snap), row, i, dc, ar, False{})) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{Input.Source{+whole, +len, +lim}, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  +k = {Loop.Fixed{Input.Source{whole, len, lim}, env, init, start, lead, asc, cap, depth} : Loop.Fixed}
  Dispatch.cached(f, k, Cache.Snapshot{rows, tab, n}, hist, ix, row, s, p, i, dc, st, ar, R.QLive{ar}, room, False{},
    (budget, (valid, (at, (read, cur)))), buffer, active, ready, named, goal)

def below(+f: Nat, +fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    -ar: R.Ar, +st: R.Vm, +room: Nat,
    ready: Round.Ready(snap, hist, Live.Depth(fix), Live.CacheCap(fix), ix, Live.Engine(fix)),
    buffer: Cold.ready(ar, R.QLive{ar}, Resume.mapped(fix, st), room, hist, Live.Engine(fix)),
    active: Idle.Active(Warm.start(fix), R.QLive{ar}), named: Induct.Named(st, snap, row), goal: Induct.Goal(f, fix)) ->
    Live.Below(f, fix, Snap.table(snap), ix, Snap.count(snap), row, ar, st):
  Cache.Snapshot{+rows, +tab, +n} = snap
  after(f, fix, Cache.Snapshot{rows, tab, n}, hist, ix, row, ar, st, room, ready, buffer, active, named, goal)
