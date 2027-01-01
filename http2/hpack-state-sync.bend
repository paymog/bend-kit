import Base
import ./hpack.bend as Hp
import ./hpack-table-proof.bend as Table

def with_table(r: List<&2, Hp.Field> & (U32 & U32), allowed: U32, pending: Maybe<&2, U32>, minimum: Maybe<&2, U32>) -> Hp.State:
  (xs, (used, cap)) = r
  Hp.State{xs, used, cap, allowed, pending, minimum}

def allowed(st: Hp.State) -> U32:
  Hp.State{xs, used, cap, lim, pending, minimum} = st
  lim

def pending(st: Hp.State) -> Maybe<&2, U32>:
  Hp.State{xs, used, cap, lim, wait, minimum} = st
  wait

def minimum(st: Hp.State) -> Maybe<&2, U32>:
  Hp.State{xs, used, cap, lim, pending, floor} = st
  floor

def split(st: Hp.State) -> {st == with_table(Table.table(st), allowed(st), pending(st), minimum(st)) : Hp.State}:
  match st:
    case Hp.State{xs, used, cap, lim, wait, floor}: {==}

def indexed.same(+i: U32, r: List<&2, Hp.Field> & (U32 & U32), +a: U32, +p: Maybe<&2, U32>, +m: Maybe<&2, U32>,
    +b: U32, +q: Maybe<&2, U32>, +n: Maybe<&2, U32>) ->
    {Hp.indexed(i, with_table(r, a, p, m)) == Hp.indexed(i, with_table(r, b, q, n)) : Maybe<&2, Hp.Field>}:
  (xs, (used, cap)) = r
  {==}

def indexed(+i: U32, +enc: Hp.State, +dec: Hp.State, same: {Table.table(enc) == Table.table(dec) : List<&2, Hp.Field> & (U32 & U32)}) ->
    {Hp.indexed(i, enc) == Hp.indexed(i, dec) : Maybe<&2, Hp.Field>}:
  %Equal.sym(Hp.State, enc, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc)), split(enc)) :
    {Hp.indexed(i, _) == Hp.indexed(i, dec) : Maybe<&2, Hp.Field>}
  %Equal.sym(Hp.State, dec, with_table(Table.table(dec), allowed(dec), pending(dec), minimum(dec)), split(dec)) :
    {Hp.indexed(i, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc))) == Hp.indexed(i, _) : Maybe<&2, Hp.Field>}
  %same : {Hp.indexed(i, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc))) ==
    Hp.indexed(i, with_table(_, allowed(dec), pending(dec), minimum(dec))) : Maybe<&2, Hp.Field>}
  indexed.same(i, Table.table(enc), allowed(enc), pending(enc), minimum(enc), allowed(dec), pending(dec), minimum(dec))

def insert.same(+f: Hp.Field, r: List<&2, Hp.Field> & (U32 & U32), +a: U32, +p: Maybe<&2, U32>, +m: Maybe<&2, U32>,
    +b: U32, +q: Maybe<&2, U32>, +n: Maybe<&2, U32>) ->
    {Table.table(Hp.table.insert(f, with_table(r, a, p, m))) == Table.table(Hp.table.insert(f, with_table(r, b, q, n))) : List<&2, Hp.Field> & (U32 & U32)}:
  (xs, (used, cap)) = r
  Table.insert(f, xs, used, cap, a, p, m, b, q, n)

def insert(+f: Hp.Field, +enc: Hp.State, +dec: Hp.State, same: {Table.table(enc) == Table.table(dec) : List<&2, Hp.Field> & (U32 & U32)}) ->
    {Table.table(Hp.table.insert(f, enc)) == Table.table(Hp.table.insert(f, dec)) : List<&2, Hp.Field> & (U32 & U32)}:
  %Equal.sym(Hp.State, enc, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc)), split(enc)) :
    {Table.table(Hp.table.insert(f, _)) == Table.table(Hp.table.insert(f, dec)) : List<&2, Hp.Field> & (U32 & U32)}
  %Equal.sym(Hp.State, dec, with_table(Table.table(dec), allowed(dec), pending(dec), minimum(dec)), split(dec)) :
    {Table.table(Hp.table.insert(f, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc)))) ==
     Table.table(Hp.table.insert(f, _)) : List<&2, Hp.Field> & (U32 & U32)}
  %same : {Table.table(Hp.table.insert(f, with_table(Table.table(enc), allowed(enc), pending(enc), minimum(enc)))) ==
    Table.table(Hp.table.insert(f, with_table(_, allowed(dec), pending(dec), minimum(dec)))) : List<&2, Hp.Field> & (U32 & U32)}
  insert.same(f, Table.table(enc), allowed(enc), pending(enc), minimum(enc), allowed(dec), pending(dec), minimum(dec))

def ready.trim(r: List<&2, Hp.Field> & U32, +n: U32, +lim: U32, +p: Maybe<&2, U32>, +m: Maybe<&2, U32>) ->
    {Hp.decode.ready(Hp.table.trimmed(r, n, lim, p, m)) == Maybe.is_none(&2, U32, p) : Bool}:
  (xs, used) = r
  {==}

def ready.room(room: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +lim: U32,
    +p: Maybe<&2, U32>, +m: Maybe<&2, U32>) ->
    {Hp.decode.ready(Hp.table.add(room, f, Hp.field.size(f), xs, used, cap, lim, p, m)) == Maybe.is_none(&2, U32, p) : Bool}:
  match room:
    case True{}: {==}
    case False{}: ready.trim(Hp.table.prepend(f, Hp.field.size(f), Hp.table.evict(xs, used, U32.sub(cap, Hp.field.size(f)))), cap, lim, p, m)

def ready.big(big: Bool, +f: Hp.Field, +xs: List<&2, Hp.Field>, +used: U32, +cap: U32, +lim: U32,
    +p: Maybe<&2, U32>, +m: Maybe<&2, U32>) ->
    {Hp.decode.ready(Hp.table.oversize(big, f, Hp.field.size(f), xs, used, cap, lim, p, m)) == Maybe.is_none(&2, U32, p) : Bool}:
  match big:
    case True{}: {==}
    case False{}: ready.room(U32.is_le(used, U32.sub(cap, Hp.field.size(f))), f, xs, used, cap, lim, p, m)

def ready.insert(+f: Hp.Field, +st: Hp.State) -> {Hp.decode.ready(Hp.table.insert(f, st)) == Hp.decode.ready(st) : Bool}:
  Hp.State{xs, used, +cap, lim, p, m} = st
  ready.big(U32.is_gt(Hp.field.size(f), cap), f, xs, used, cap, lim, p, m)
