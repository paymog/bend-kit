import Base
import ./hpack.bend as Hp
import ./hpack-dynamic-index.bend as Index
import ./hpack-match-proof.bend as Match

def reverse(+xs: List<&2, Hp.Field>, +acc: List<&2, Hp.Field>, source: Index.Modes(xs), dest: Index.Modes(acc)) ->
    Index.Modes(List.reverse.go(&2, Hp.Field, xs, acc)):
  match xs:
    case Nil{}: dest
    case Con{+f, +tail}:
      (mode, rest) = source
      reverse(tail, Con{f, acc}, rest, (mode, dest))

def items(r: List<&2, Hp.Field> & U32) -> List<&2, Hp.Field>:
  (xs, used) = r
  xs

def trim.step(fits: Bool, +field: Hp.Field, +acc: List<&2, Hp.Field>, mode: {Match.mode(field) == 0 : U32}, dest: Index.Modes(acc)) ->
    Index.Modes(Bool.pick(List<&2, Hp.Field>, fits, Con{field, acc}, acc)):
  match fits:
    case True{}: (mode, dest)
    case False{}: dest

def trim(+xs: List<&2, Hp.Field>, +keep: Bool, +acc: List<&2, Hp.Field>, +room: U32, +used: U32,
    source: Index.Modes(xs), dest: Index.Modes(acc)) -> Index.Modes(items(Hp.table.trim.go(xs, room, keep, acc, used))):
  match xs keep:
    case Nil{} True{}: reverse(acc, Nil{}, dest, Unit{})
    case Nil{} False{}: reverse(acc, Nil{}, dest, Unit{})
    case Con{field, tail} False{}: reverse(acc, Nil{}, dest, Unit{})
    case Con{+field, +tail} True{}:
      (mode, rest) = source
      +cost = Hp.field.size(field)
      +fits = U32.is_le(cost, room)
      trim(tail, fits, Bool.pick(List<&2, Hp.Field>, fits, Con{field, acc}, acc),
        Bool.pick(U32, fits, U32.sub(room, cost), 0), Bool.pick(U32, fits, U32.add(used, cost), used),
        rest, trim.step(fits, field, acc, mode, dest))

def trimmed(r: List<&2, Hp.Field> & U32, +capacity: U32, +allowed: U32, +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>,
    modes: Index.Modes(items(r))) -> Index.Modes(Index.entries(Hp.table.trimmed(r, capacity, allowed, pending, minimum))):
  (+xs, used) = r
  modes

def resize(+n: U32, +st: Hp.State, modes: Index.Modes(Index.entries(st))) -> Index.Modes(Index.entries(Hp.table.resize(n, st))):
  Hp.State{+xs, used, capacity, allowed, pending, minimum} = st
  trimmed(Hp.table.trim(xs, n), n, allowed, pending, minimum, trim(xs, True{}, Nil{}, n, 0, modes, Unit{}))

def add(room: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, mode: {Match.mode(f) == 0 : U32}, modes: Index.Modes(xs)) ->
    Index.Modes(Index.entries(Hp.table.add(room, f, xs, used, capacity, allowed, pending, minimum))):
  match room:
    case True{}: (mode, modes)
    case False{}:
      +all : List<&2, Hp.Field> = Con{f, xs}
      trimmed(Hp.table.trim(all, capacity), capacity, allowed, pending, minimum,
        trim(all, True{}, Nil{}, capacity, 0, (mode, modes), Unit{}))

def oversize(big: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +capacity: U32, +allowed: U32,
    +pending: Maybe<&2, U32>, +minimum: Maybe<&2, U32>, mode: {Match.mode(f) == 0 : U32}, modes: Index.Modes(xs)) ->
    Index.Modes(Index.entries(Hp.table.oversize(big, f, xs, used, capacity, allowed, pending, minimum))):
  match big:
    case True{}: Unit{}
    case False{}:
      add(U32.is_le(used, U32.sub(capacity, Hp.field.size(f))), f, xs, used, capacity, allowed, pending, minimum, mode, modes)

def insert(+f: Hp.Field, +st: Hp.State, mode: {Match.mode(f) == 0 : U32}, modes: Index.Modes(Index.entries(st))) ->
    Index.Modes(Index.entries(Hp.table.insert(f, st))):
  Hp.State{xs, used, +capacity, allowed, pending, minimum} = st
  oversize(U32.is_gt(Hp.field.size(f), capacity), f, xs, used, capacity, allowed, pending, minimum, mode, modes)
