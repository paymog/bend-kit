import Base
import ./regex.bend as R
import ./capture-cache-capacity-proof.bend as Capacity
import ./capture-cache-table-proof.bend as Cache
import ./capture-cold-round-proof.bend as Cold
import ./capture-cold-buffer-proof.bend as Buffer
import ./capture-buffer-proof.bend as Loaded
import ./capture-entry-proof.bend as Entry
import ./capture-first-proof.bend as First
import ./capture-idle-cache-proof.bend as Idle
import ./capture-reset-proof.bend as Reset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def FirstRoom(start: Maybe<&2, List<&2, R.Inst>>, +room: Nat) -> Data:
  match start:
    case None{}:
      Unit
    case Some{sets}:
      N.le(First.length(sets), room)

def widen(-ar: R.Ar, st: R.Vm, -q: R.Qst, +room: Nat, +width: Nat,
    needed: N.le(width, room), loaded: Entry.loaded(st, ar, q, room)) -> N.le(width, Buffer.capacity(ar)):
  R.Vm{+xs, +best} = st
  (_, (+d, (+old, (+spare, (+n, (exact, (hd, (_, (_, (_, (_, keep))))))))))) = loaded
  %Equal.sym(R.Ar, ar, Loaded.loaded(old, spare, n, U32.shln(1, d), R.Vm{xs, best}), exact) : N.le(width, Buffer.capacity(_))
  %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : N.le(width, _)
  N.le_trans(width, room, L.pow2(d), needed, keep)

def carried(+start: Maybe<&2, List<&2, R.Inst>>, -ar: R.Ar, +st: R.Vm, -q: R.Qst, +room: Nat,
    width: FirstRoom(start, room), loaded: Entry.loaded(st, ar, q, room)) -> FirstRoom(start, Buffer.capacity(ar)):
  match start:
    case None{}:
      Unit{}
    case Some{sets}:
      widen(ar, st, q, room, First.length(sets), width, loaded)

def reserved(start: Maybe<&2, List<&2, R.Inst>>, -ar: R.Ar, guard: Idle.Active(start, R.QLive{ar})) -> FirstRoom(start, Buffer.capacity(ar)):
  match start:
    case None{}:
      Unit{}
    case Some{_}:
      guard

def active(start: Maybe<&2, List<&2, R.Inst>>, st: R.Vm, -ar: R.Ar, -q: R.Qst, +room: Nat,
    width: FirstRoom(start, room), loaded: Entry.loaded(st, ar, q, room)) -> Idle.Active(start, q):
  match start st:
    case None{} _:
      Unit{}
    case Some{+sets} R.Vm{Nil{}, None{}}:
      (status, _) = loaded
      %Equal.sym(R.Qst, q, R.QIdle{ar}, status) : Idle.Active(Some{sets}, _)
      Unit{}
    case Some{+sets} R.Vm{Nil{}, Some{+best}}:
      (status, _) = loaded
      %Equal.sym(R.Qst, q, R.QDone{best}, status) : Idle.Active(Some{sets}, _)
      Unit{}
    case Some{+sets} R.Vm{Con{+h, +t}, +best}:
      (+status, cert) = loaded
      %Equal.sym(R.Qst, q, R.QLive{ar}, status) : Idle.Active(Some{sets}, _)
      widen(ar, R.Vm{h <> t, best}, q, room, First.length(sets), width, (status, cert))

def kept(st: R.Vm, -ar: R.Ar, -q: R.Qst, +start: Maybe<&2, List<&2, R.Inst>>,
    +hist: Cache.History, +env: Cache.Machine, +room: Nat, width: FirstRoom(start, room),
    reserve: Capacity.Reserves(hist, env, room), loaded: Entry.loaded(st, ar, q, room)) ->
    Cold.ready(ar, q, st, room, hist, env) & Idle.Active(start, q):
  R.Vm{+xs, +best} = st
  (+status, (+d, (+a, (+b, (+count, (+same, (+hd, (+live, (+size, (+os, (+ss, lower))))))))))) = loaded
  +prior : N.le(room, L.pow2(d)) = lower
  +vm = {R.Vm{xs, best} : R.Vm}
  -expected = Loaded.loaded(a, b, count, U32.shln(1, d), vm)
  after : Capacity.Reserves(hist, env, Buffer.capacity(ar)) =
    (%Equal.sym(R.Ar, ar, expected, same) : Capacity.Reserves(hist, env, Buffer.capacity(_));
      %Equal.sym(Nat, U32.to_nat(U32.shln(1, d)), L.pow2(d), Reset.cap.nat(d, hd)) : Capacity.Reserves(hist, env, _);
      Capacity.widen(hist, env, room, L.pow2(d), prior, reserve))
  (((status, (d, (a, (b, (count, (same, (hd, (live, (size, (os, (ss, prior))))))))))), after),
    active(start, vm, ar, q, room, width, (status, (d, (a, (b, (count, (same, (hd, (live, (size, (os, (ss, prior)))))))))))))
