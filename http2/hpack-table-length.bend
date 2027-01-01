import Base
import ./hpack.bend as Hp
import ./hpack-dynamic-index.bend as Index
import ./hpack-table-modes.bend as Modes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def count(xs: List<&2, Hp.Field>) -> Nat:
  List.length(&2, Hp.Field, xs)

def reverse(+xs: List<&2, Hp.Field>, +acc: List<&2, Hp.Field>) ->
    {count(List.reverse.go(&2, Hp.Field, xs, acc)) == Nat.add(count(xs), count(acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+f, +tail}:
      %MNat.add_succ(count(tail), count(acc)) : {count(List.reverse.go(&2, Hp.Field, tail, Con{f, acc})) == _ : Nat}
      reverse(tail, Con{f, acc})

def reverse.bound(+xs: List<&2, Hp.Field>, +acc: List<&2, Hp.Field>) ->
    MNat.le(count(List.reverse(&2, Hp.Field, acc)), Nat.add(count(xs), count(acc))):
  %Equal.sym(Nat, count(List.reverse(&2, Hp.Field, acc)), Nat.add(count(acc), 0n), reverse(acc, Nil{})) :
    MNat.le(_, Nat.add(count(xs), count(acc)))
  %Equal.sym(Nat, Nat.add(count(acc), 0n), count(acc), MNat.add_zero(count(acc))) : MNat.le(_, Nat.add(count(xs), count(acc)))
  MNat.le_add_left(count(acc), count(xs))

def trim.step(fits: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +acc: List<&2, Hp.Field>) ->
    MNat.le(Nat.add(count(xs), count(Bool.pick(List<&2, Hp.Field>, fits, Con{f, acc}, acc))), Nat.add(1n+count(xs), count(acc))):
  match fits:
    case True{}:
      %Equal.sym(Nat, Nat.add(count(xs), 1n+count(acc)), 1n+Nat.add(count(xs), count(acc)), MNat.add_succ(count(xs), count(acc))) :
        MNat.le(_, 1n+Nat.add(count(xs), count(acc)))
      MNat.le_refl(1n+Nat.add(count(xs), count(acc)))
    case False{}:
      +n = Nat.add(count(xs), count(acc))
      MNat.le_of_lt(n, 1n+n, MNat.lt_succ_self(n))

def trim(+xs: List<&2, Hp.Field>, +keep: Bool, +acc: List<&2, Hp.Field>, +room: U32, +used: U32) ->
    MNat.le(count(Modes.items(Hp.table.trim.go(xs, room, keep, acc, used))), Nat.add(count(xs), count(acc))):
  match xs keep:
    case Nil{} True{}: reverse.bound(Nil{}, acc)
    case Nil{} False{}: reverse.bound(Nil{}, acc)
    case Con{+f, +tail} False{}: reverse.bound(Con{f, tail}, acc)
    case Con{+f, +tail} True{}:
      +cost = Hp.field.size(f)
      +fits = U32.is_le(cost, room)
      +next = Bool.pick(List<&2, Hp.Field>, fits, Con{f, acc}, acc)
      +left = Bool.pick(U32, fits, U32.sub(room, cost), 0)
      +size = Bool.pick(U32, fits, U32.add(used, cost), used)
      MNat.le_trans(count(Modes.items(Hp.table.trim.go(tail, left, fits, next, size))), Nat.add(count(tail), count(next)),
        Nat.add(1n+count(tail), count(acc)), trim(tail, fits, next, left, size), trim.step(fits, f, tail, acc))

def trimmed(r: List<&2, Hp.Field> & U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, +bound: Nat,
    fits: MNat.le(count(Modes.items(r)), bound)) -> MNat.le(count(Index.entries(Hp.table.trimmed(r, capacity, allowed, pending, minimum))), bound):
  (xs, used) = r
  fits

def bound(+xs: List<&2, Hp.Field>, +capacity: U32) -> MNat.le(count(Modes.items(Hp.table.trim(xs, capacity))), count(xs)):
  %MNat.add_zero(count(xs)) : MNat.le(count(Modes.items(Hp.table.trim(xs, capacity))), _)
  trim(xs, True{}, Nil{}, capacity, 0)

def resize(+n: U32, +st: Hp.State) -> MNat.le(count(Index.entries(Hp.table.resize(n, st))), count(Index.entries(st))):
  Hp.State{+xs, used, cap, allowed, pending, minimum} = st
  trimmed(Hp.table.trim(xs, n), n, allowed, pending, minimum, count(xs), bound(xs, n))

def keep(fits: Bool, +field: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +n: Nat, bound: MNat.le(count(xs), n)) ->
    MNat.le(count(Modes.items(Hp.table.keep(fits, field, xs, used))), 1n+n):
  match fits:
    case True{}: MNat.succ_le_succ(count(xs), n, bound)
    case False{}: MNat.zero_le(1n+n)

def restore(+field: Hp.Field, +room: U32, r: List<&2, Hp.Field> & U32, +n: Nat, bound: MNat.le(count(Modes.items(r)), n)) ->
    MNat.le(count(Modes.items(Hp.table.restore(field, room, r))), 1n+n):
  (+xs, +used) = r
  keep(U32.is_le(used, room), field, xs, used, n, bound)

def evict(+xs: List<&2, Hp.Field>, +used: U32, +room: U32) -> MNat.le(count(Modes.items(Hp.table.evict(xs, used, room))), count(xs)):
  match xs:
    case Nil{}: MNat.le_refl(0n)
    case Con{+f, +tail}:
      restore(f, room, Hp.table.evict(tail, used, room), count(tail), evict(tail, used, room))

def prepend(+field: Hp.Field, +cost: U32, r: List<&2, Hp.Field> & U32, +n: Nat, bound: MNat.le(count(Modes.items(r)), n)) ->
    MNat.le(count(Modes.items(Hp.table.prepend(field, cost, r))), 1n+n):
  (+xs, used) = r
  MNat.succ_le_succ(count(xs), n, bound)

def add(room: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +allowed: U32,
    +p: Maybe<&2, U32>, +m: Maybe<&2, U32>) ->
    MNat.le(count(Index.entries(Hp.table.add(room, f, Hp.field.size(f), xs, used, cap, allowed, p, m))), 1n+count(xs)):
  match room:
    case True{}: MNat.le_refl(1n+count(xs))
    case False{}:
      +cost = Hp.field.size(f)
      +left = U32.sub(cap, cost)
      trimmed(Hp.table.prepend(f, cost, Hp.table.evict(xs, used, left)), cap, allowed, p, m, 1n+count(xs),
        prepend(f, cost, Hp.table.evict(xs, used, left), count(xs), evict(xs, used, left)))

def oversize(big: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +allowed: U32,
    +p: Maybe<&2, U32>, +m: Maybe<&2, U32>) ->
    MNat.le(count(Index.entries(Hp.table.oversize(big, f, Hp.field.size(f), xs, used, cap, allowed, p, m))), 1n+count(xs)):
  match big:
    case True{}: {==}
    case False{}: add(U32.is_le(used, U32.sub(cap, Hp.field.size(f))), f, xs, used, cap, allowed, p, m)

def insert(+f: Hp.Field, +st: Hp.State) -> MNat.le(count(Index.entries(Hp.table.insert(f, st))), 1n+count(Index.entries(st))):
  Hp.State{xs, used, +cap, allowed, p, m} = st
  oversize(U32.is_gt(Hp.field.size(f), cap), f, xs, used, cap, allowed, p, m)
