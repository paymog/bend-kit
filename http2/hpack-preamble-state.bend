import Base
import ./hpack.bend as Hp
import ./hpack-preamble-proof.bend as Preamble
import ./hpack-preamble-decode.bend as Decode
import ./hpack-state-sync.bend as Sync
import ./hpack-field-pair.bend as Pair
import ./hpack-table-proof.bend as Table
import ./hpack-dynamic-index.bend as Index
import ./hpack-table-length.bend as Length
import ./hpack-table-modes.bend as Modes
import ./hpack-budgets.bend as Budget
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def updated(+n: U32, st: Hp.State) -> Hp.State:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  Hp.table.trimmed(Hp.table.trim(xs, n), n, peer, None{}, None{})

def ready(st: Hp.State) -> {Hp.decode.ready(st) == Maybe.is_none(&2, U32, Sync.pending(st)) : Bool}:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  {==}

def updated.ready(+n: U32, st: Hp.State) -> {Hp.decode.ready(updated(n, st)) == True{} : Bool}:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  Sync.ready.trim(Hp.table.trim(xs, n), n, peer, None{}, None{})
def resize.same(+n: U32, table: List<&2, Hp.Field> & (U32 & U32), +a: U32, +p: Maybe<&2, U32>, +m: Maybe<&2, U32>,
    +b: U32, +q: Maybe<&2, U32>, +r: Maybe<&2, U32>) ->
    Pair.Same(Hp.table.resize(n, Sync.with_table(table, a, p, m)), Hp.table.resize(n, Sync.with_table(table, b, q, r))):
  (xs, (used, cap)) = table
  Table.resize(xs, used, cap, n, a, p, m, b, q, r)


def trim.table(+n: U32, +st: Hp.State) -> Pair.Same(Hp.table.resize(n, st), updated(n, st)):
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  Table.trimmed(Hp.table.trim(xs, n), n, peer, pending, minimum, peer, None{}, None{})

def resize.table(+n: U32, +enc: Hp.State, +dec: Hp.State, same: Pair.Same(enc, dec)) -> Pair.Same(Hp.table.resize(n, enc), Hp.table.resize(n, dec)):
  %Equal.sym(Hp.State, enc, Sync.with_table(Table.table(enc), Sync.allowed(enc), Sync.pending(enc), Sync.minimum(enc)), Sync.split(enc)) :
    Pair.Same(Hp.table.resize(n, _), Hp.table.resize(n, dec))
  %Equal.sym(Hp.State, dec, Sync.with_table(Table.table(dec), Sync.allowed(dec), Sync.pending(dec), Sync.minimum(dec)), Sync.split(dec)) :
    Pair.Same(Hp.table.resize(n, Sync.with_table(Table.table(enc), Sync.allowed(enc), Sync.pending(enc), Sync.minimum(enc))), Hp.table.resize(n, _))
  %same : Pair.Same(Hp.table.resize(n, Sync.with_table(Table.table(enc), Sync.allowed(enc), Sync.pending(enc), Sync.minimum(enc))),
    Hp.table.resize(n, Sync.with_table(_, Sync.allowed(dec), Sync.pending(dec), Sync.minimum(dec))))
  resize.same(n, Table.table(enc), Sync.allowed(enc), Sync.pending(enc), Sync.minimum(enc), Sync.allowed(dec), Sync.pending(dec), Sync.minimum(dec))

def enc(+sizes: List<&2, U32>, st: Hp.State) -> Hp.State:
  match sizes:
    case Nil{}: st
    case Con{n, tail}:
      +after = Preamble.after(Con{n, tail}, st)
      Sync.with_table(Table.table(after), Sync.allowed(after), None{}, None{})

def cleared(+st: Hp.State, -pieces: List<&1, Bytes.Bytes>) ->
    {Hp.encode.cleared(st, pieces) == (Sync.with_table(Table.table(st), Sync.allowed(st), None{}, None{}), pieces) : Hp.State & List<&1, Bytes.Bytes>}:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  {==}

def result(+sizes: List<&2, U32>, +st: Hp.State) ->
    {Preamble.result(sizes, st) == (enc(sizes, st), Preamble.pieces(sizes)) : Hp.State & List<&1, Bytes.Bytes>}:
  match sizes:
    case Nil{}: {==}
    case Con{+n, +tail}:
      +after = Preamble.after(Con{n, tail}, st)
      cleared(after, Preamble.pieces(Con{n, tail}))

def final.step(+n: U32, +tail: List<&2, U32>, +st: Hp.State) ->
    {Decode.final(Con{n, tail}, st) == Decode.final(tail, updated(n, st)) : Hp.State}:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  {==}

def final.ready(+sizes: List<&2, U32>, +st: Hp.State, ok: {Hp.decode.ready(st) == True{} : Bool}) ->
    {Hp.decode.ready(Decode.final(sizes, st)) == True{} : Bool}:
  match sizes:
    case Nil{}: ok
    case Con{+n, +tail}:
      %Equal.sym(Hp.State, Decode.final(Con{n, tail}, st), Decode.final(tail, updated(n, st)), final.step(n, tail, st)) :
        {Hp.decode.ready(_) == True{} : Bool}
      final.ready(tail, updated(n, st), updated.ready(n, st))

def ready.after(+sizes: List<&2, U32>, +st: Hp.State,
    allowed: Preamble.Allows(sizes, Sync.allowed(st), Sync.minimum(st), Maybe.is_none(&2, U32, Sync.pending(st)))) ->
    {Hp.decode.ready(Decode.final(sizes, st)) == True{} : Bool}:
  match sizes:
    case Nil{}:
      %Equal.sym(Bool, Hp.decode.ready(st), Maybe.is_none(&2, U32, Sync.pending(st)), ready(st)) : {_ == True{} : Bool}
      allowed
    case Con{+n, +tail}:
      %Equal.sym(Hp.State, Decode.final(Con{n, tail}, st), Decode.final(tail, updated(n, st)), final.step(n, tail, st)) :
        {Hp.decode.ready(_) == True{} : Bool}
      final.ready(tail, updated(n, st), updated.ready(n, st))

def table.with(r: List<&2, Hp.Field> & (U32 & U32), +peer: U32) ->
    {Table.table(Sync.with_table(r, peer, None{}, None{})) == r : List<&2, Hp.Field> & (U32 & U32)}:
  (xs, (used, cap)) = r
  {==}

def after.same(+sizes: List<&2, U32>, +e: Hp.State, +d: Hp.State, same: Pair.Same(e, d)) ->
    Pair.Same(Preamble.after(sizes, e), Decode.final(sizes, d)):
  match sizes:
    case Nil{}: same
    case Con{+n, +tail}:
      %Equal.sym(Hp.State, Decode.final(Con{n, tail}, d), Decode.final(tail, updated(n, d)), final.step(n, tail, d)) :
        Pair.Same(Preamble.after(tail, Hp.table.resize(n, e)), _)
      after.same(tail, Hp.table.resize(n, e), updated(n, d),
        Equal.trans(List<&2, Hp.Field> & (U32 & U32), Table.table(Hp.table.resize(n, e)), Table.table(Hp.table.resize(n, d)),
          Table.table(updated(n, d)), resize.table(n, e, d, same), trim.table(n, d)))

def same(+sizes: List<&2, U32>, +e: Hp.State, +d: Hp.State, synced: Pair.Same(e, d)) ->
    Pair.Same(enc(sizes, e), Decode.final(sizes, d)):
  match sizes:
    case Nil{}: synced
    case Con{+n, +tail}:
      +out = Preamble.after(Con{n, tail}, e)
      %Equal.sym(List<&2, Hp.Field> & (U32 & U32), Table.table(enc(Con{n, tail}, e)), Table.table(out), table.with(Table.table(out), Sync.allowed(out))) :
        {_ == Table.table(Decode.final(Con{n, tail}, d)) : List<&2, Hp.Field> & (U32 & U32)}
      after.same(Con{n, tail}, e, d, synced)

def items(r: List<&2, Hp.Field> & (U32 & U32)) -> List<&2, Hp.Field>:
  (xs, (used, cap)) = r
  xs

def entries.with(r: List<&2, Hp.Field> & (U32 & U32), +peer: U32) ->
    {Index.entries(Sync.with_table(r, peer, None{}, None{})) == items(r) : List<&2, Hp.Field>}:
  (xs, (used, cap)) = r
  {==}

def entries.table(st: Hp.State) -> {items(Table.table(st)) == Index.entries(st) : List<&2, Hp.Field>}:
  Hp.State{xs, used, cap, peer, pending, minimum} = st
  {==}

def entries.enc(+sizes: List<&2, U32>, +st: Hp.State) ->
    {Index.entries(enc(sizes, st)) == Index.entries(Preamble.after(sizes, st)) : List<&2, Hp.Field>}:
  match sizes:
    case Nil{}: {==}
    case Con{+n, +tail}:
      +out = Preamble.after(Con{n, tail}, st)
      Equal.trans(List<&2, Hp.Field>, Index.entries(enc(Con{n, tail}, st)), items(Table.table(out)), Index.entries(out),
        entries.with(Table.table(out), Sync.allowed(out)), entries.table(out))

def length(+sizes: List<&2, U32>, +st: Hp.State) ->
    MNat.le(Length.count(Index.entries(Preamble.after(sizes, st))), Length.count(Index.entries(st))):
  match sizes:
    case Nil{}: MNat.le_refl(Length.count(Index.entries(st)))
    case Con{+n, +tail}:
      +next = Hp.table.resize(n, st)
      MNat.le_trans(Length.count(Index.entries(Preamble.after(tail, next))), Length.count(Index.entries(next)), Length.count(Index.entries(st)),
        length(tail, next), Length.resize(n, st))

def budget(+sizes: List<&2, U32>, +st: Hp.State, +n: Nat, +limit: Nat, fit: Budget.TableFits(n, st, limit)) ->
    Budget.TableFits(n, enc(sizes, st), limit):
  +a = Length.count(Index.entries(Preamble.after(sizes, st)))
  +b = Length.count(Index.entries(st))
  %Equal.sym(List<&2, Hp.Field>, Index.entries(enc(sizes, st)), Index.entries(Preamble.after(sizes, st)), entries.enc(sizes, st)) :
    MNat.lt(Nat.add(62n+Length.count(_), n), limit)
  MNat.lt_of_le_of_lt(Nat.add(62n+a, n), Nat.add(62n+b, n), limit,
    MNat.add_le_add_right(62n+a, 62n+b, n, MNat.add_le_add_left(a, b, 62n, length(sizes, st))), fit)

def modes.after(+sizes: List<&2, U32>, +st: Hp.State, modes: Index.Modes(Index.entries(st))) ->
    Index.Modes(Index.entries(Preamble.after(sizes, st))):
  match sizes:
    case Nil{}: modes
    case Con{+n, +tail}: modes.after(tail, Hp.table.resize(n, st), Modes.resize(n, st, modes))

def modes(+sizes: List<&2, U32>, +st: Hp.State, valid: Index.Modes(Index.entries(st))) -> Index.Modes(Index.entries(enc(sizes, st))):
  %Equal.sym(List<&2, Hp.Field>, Index.entries(enc(sizes, st)), Index.entries(Preamble.after(sizes, st)), entries.enc(sizes, st)) : Index.Modes(_)
  modes.after(sizes, st, valid)
