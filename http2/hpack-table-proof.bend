import Base
import ./hpack.bend as Hp

def table(st: Hp.State) -> List<&2, Hp.Field> & (U32 & U32):
  Hp.State{xs, used, capacity, allowed, pending, minimum} = st
  (xs, (used, capacity))

def trimmed(r: List<&2, Hp.Field> & U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +peer: U32, +waiting: Maybe<&2, U32>, +floor: Maybe<&2, U32>) ->
    {table(Hp.table.trimmed(r, capacity, allowed, pending, minimum)) == table(Hp.table.trimmed(r, capacity, peer, waiting, floor)) : List<&2, Hp.Field> & (U32 & U32)}:
  (+xs, +used) = r
  {==}

def resize(+xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +n: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +peer: U32, +waiting: Maybe<&2, U32>, +floor: Maybe<&2, U32>) ->
    {table(Hp.table.resize(n, Hp.State{xs, used, capacity, allowed, pending, minimum})) ==
      table(Hp.table.resize(n, Hp.State{xs, used, capacity, peer, waiting, floor})) : List<&2, Hp.Field> & (U32 & U32)}:
  trimmed(Hp.table.trim(xs, n), n, allowed, pending, minimum, peer, waiting, floor)

def add(room: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +peer: U32, +waiting: Maybe<&2, U32>, +floor: Maybe<&2, U32>) ->
    {table(Hp.table.add(room, f, Hp.field.size(f), xs, used, capacity, allowed, pending, minimum)) ==
      table(Hp.table.add(room, f, Hp.field.size(f), xs, used, capacity, peer, waiting, floor)) : List<&2, Hp.Field> & (U32 & U32)}:
  match room:
    case True{}: {==}
    case False{}: trimmed(Hp.table.prepend(f, Hp.field.size(f), Hp.table.evict(xs, used, U32.sub(capacity, Hp.field.size(f)))), capacity, allowed, pending, minimum, peer, waiting, floor)

def oversize(oversize: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +peer: U32, +waiting: Maybe<&2, U32>, +floor: Maybe<&2, U32>) ->
    {table(Hp.table.oversize(oversize, f, Hp.field.size(f), xs, used, capacity, allowed, pending, minimum)) ==
      table(Hp.table.oversize(oversize, f, Hp.field.size(f), xs, used, capacity, peer, waiting, floor)) : List<&2, Hp.Field> & (U32 & U32)}:
  match oversize:
    case True{}: {==}
    case False{}: add(U32.is_le(used, U32.sub(capacity, Hp.field.size(f))), f, xs, used, capacity, allowed, pending, minimum, peer, waiting, floor)

def insert(+f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    +peer: U32, +waiting: Maybe<&2, U32>, +floor: Maybe<&2, U32>) ->
    {table(Hp.table.insert(f, Hp.State{xs, used, capacity, allowed, pending, minimum})) ==
      table(Hp.table.insert(f, Hp.State{xs, used, capacity, peer, waiting, floor})) : List<&2, Hp.Field> & (U32 & U32)}:
  oversize(U32.is_gt(Hp.field.size(f), capacity), f, xs, used, capacity, allowed, pending, minimum, peer, waiting, floor)
