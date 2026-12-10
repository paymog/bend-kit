import Base
import ./regex.bend as R
import ./byte-pike-run-proof.bend as Input
import ./capture-array-proof.bend as Ar
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-buffer-proof.bend as Buffer
import ./capture-entry-proof.bend as Entry
import ./capture-fill-proof.bend as Fill
import ./capture-idle-cache-proof.bend as Idle
import ./capture-idle-step-proof.bend as Loop
import ./capture-live-same-proof.bend as Live
import ./capture-live-warm-proof.bend as Warm
import ./capture-loop-cold-resume-proof.bend as Map
import ./capture-loop-resume-proof.bend as Resume
import ./capture-loop-state-proof.bend as State
import ./capture-proof.bend as Cap
import ./capture-reset-proof.bend as Reset
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Expose the physical base trees and the scalar count without reading the arrays.
def Ready(+fix: Loop.Fixed, +hist: Cache.History, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    -ar: R.Ar, -q: R.Qst, +last: U32) -> Type:
  +st = {R.Vm{h <> xs, best} : R.Vm}
  +mapped = Cap.threads(Cap.Utf8Offsets{Loop.whole(fix)}, h <> xs)
  (&base:T.Tree<R.Th> -> &spare:T.Tree<R.Th> -> &n:U32 -> &d:Nat ->
    {ar == Warm.existing(fix, base, spare, n, d, st) : R.Ar} & {q == R.QLive{ar} : R.Qst} &
    N.lt(d, 32n) & {U32.to_nat(n) == Same.count(mapped) : Nat} & N.le(Same.count(mapped), L.pow2(d)) &
    A.Shape(R.Th, d, base) & A.Shape(R.Th, d, Ar.filled(mapped, base, 0)) & A.Shape(R.Th, d, spare) &
    {R.qa.status(Warm.existing(fix, base, spare, n, d, st)) == R.QLive{Warm.existing(fix, base, spare, n, d, st)} : R.Qst} &
    N.le(Same.count(h <> xs), U32.to_nat(last)) & State.FirstRoom(Warm.start(fix), L.pow2(d)) &
    Capacity.Reserves(hist, Live.Engine(fix), L.pow2(d)) &
    {R.ar.vm(ar) == (ar, Resume.mapped(fix, st)) : R.Ar & R.Vm})

def pack(fix: Loop.Fixed, +hist: Cache.History, +h: R.Th, +xs: List<&2, R.Th>, +best: Maybe<&2, List<&2, Maybe<&2, U32>>>,
    -ar: R.Ar, -q: R.Qst, +room: Nat, +last: U32,
    loaded: Entry.loaded(Resume.mapped(fix, R.Vm{h <> xs, best}), ar, q, room),
    reserve: Capacity.Reserves(hist, Live.Engine(fix), Buffer.capacity(ar)), active: Idle.Active(Warm.start(fix), q),
    max: (@n:U32 -> N.le(U32.to_nat(n), U32.to_nat(last)))) -> Ready(fix, hist, h, xs, best, ar, q, last):
  Loop.Fixed{+src, +env, +init, +start, +lead, +asc, +cap, +depth} = fix
  (+status, (+d, (+a, (+b, (+n, (+eq, (+hd, (+used, (+count, (+os, (+ss, lower))))))))))) = loaded
  +proj = {Cap.Utf8Offsets{Input.source.whole(src)} : Cap.Projection}
  +bs = Cap.threads(proj, h <> xs)
  +mb = Cap.best(proj, best)
  +natCap = Reset.cap.nat(d, hd)
  +exact = Equal.trans(Nat, Same.count(h <> xs), Same.count(bs), U32.to_nat(n),
    Equal.sym(Nat, Same.count(bs), Same.count(h <> xs), Map.mapped.count(proj, h <> xs)),
    Equal.sym(Nat, U32.to_nat(n), Same.count(bs), count))
  fit : N.le(Same.count(h <> xs), U32.to_nat(last)) = (%Equal.sym(Nat, Same.count(h <> xs), U32.to_nat(n), exact) : N.le(_, U32.to_nat(last)); max(n))
  width : State.FirstRoom(start, L.pow2(d)) =
    (%natCap : State.FirstRoom(start, _);
      %eq : State.FirstRoom(start, Buffer.capacity(_));
      State.reserved(start, ar, (%status : Idle.Active(start, _); active)))
  kept : Capacity.Reserves(hist, env, L.pow2(d)) =
    (%natCap : Capacity.Reserves(hist, env, _);
      %eq : Capacity.Reserves(hist, env, Buffer.capacity(_)); reserve)
  +filled = Ar.filled(bs, a, 0)
  physical = Reset.status.words(bs, mb, T.reify(R.Th, filled), T.reify(R.Th, b), n, U32.shln(1, d), count)
  vm = Reset.readback(ar, bs, mb, room, (d, a, b, n, eq, hd, used, count, os, ss, lower))
  (a, b, n, d, eq, status, hd, count, used, os, Fill.filled.shape(bs, d, a, 0, os), ss, physical, fit, width, kept, vm)
