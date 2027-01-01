import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-resume-proof.bend as Snap
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-loop-induct-proof.bend as Induct
import ./capture-loop-terminal-proof.bend as Term
import ./capture-spin-ready-proof.bend as Spin
import ./capture-spin-refine-proof.bend as Refine
import ./pike-skip-proof.bend as Pike
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-spec.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def after(+f: Nat, fix: Loop.Fixed, snap: Cache.Snapshot, +hist: Cache.History, +ix: R.Trie<List<&2, R.Ix>>, +row: U32,
    +s: String, +p: U32, +i: U32, +st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat, -got: R.Qa,
    ready: Induct.Ready(fix, snap, hist, ix, row, st, ar, q, room), goal: Induct.Goal(f, fix),
    budget: N.le(1n+String.length(s), f), valid: S.scalars(s),
    spun: Spin.After(f, Loop.source(fix), s, p, i, Snap.table(snap), ix, Snap.count(snap), row,
      Live.CacheCap(fix), q, got, Live.Engine(fix), Live.Init(fix), st)) ->
    {Loop.iterate(f, fix, got) == Loop.model(fix, s, p, st) : Input.Answer()}:
  Loop.Fixed{Input.Source{+whole, +len, +limit}, Cache.Machine{+prog, +close, +slots, +any}, +init, +start, +lead, +asc, +cap, +d} = fix
  Cache.Snapshot{+rows, +tab, +n} = snap
  (+walked, (_, (scalar, (+dc, (at, (read, (aligned, moved))))))) = spun
  +src = {Input.Source{whole, len, limit} : Input.Source}
  +k = {Loop.Fixed{src, Cache.Machine{prog, close, slots, any}, init, start, lead, asc, cap, d} : Loop.Fixed}
  +snapshot = {Cache.Snapshot{rows, tab, n} : Cache.Snapshot}
  +tail = String.drop(s, walked)
  +pos = Packed.advance(walked, p)
  +byte = Packed.advance(walked, i)
  -qa = Term.qa(k, snapshot, ix, row, byte, dc, q, False{})
  -want = Loop.model(k, s, p, st)
  -then = Loop.model(k, tail, pos, st)
  cursor : Induct.Cursor(f, src, tail, pos, byte, dc) =
    (N.le_trans(1n+String.length(tail), 1n+String.length(s), f, Input.drop.bound(walked, s), budget),
      (Input.drop.scalars(walked, s, valid), (at, (read, aligned))))
  Equal.trans(Input.Answer(), Loop.iterate(f, k, got), Loop.iterate(f, k, qa), want,
    Equal.cong(R.Qa, Input.Answer(), u => Loop.iterate(f, k, u), got, qa, moved),
    Equal.trans(Input.Answer(), Loop.iterate(f, k, qa), then, want,
      goal(snapshot, hist, ix, row, tail, pos, byte, dc, st, ar, q, room, False{}, cursor, ready),
      Equal.cong(Refine.Answer(), Input.Answer(), Input.output(Loop.whole(k)), Pike.ref(tail, Loop.runner(k), pos, st), Pike.ref(s, Loop.runner(k), p, st),
        Equal.sym(Refine.Answer(), Pike.ref(s, Loop.runner(k), p, st), Pike.ref(tail, Loop.runner(k), pos, st), scalar))))
