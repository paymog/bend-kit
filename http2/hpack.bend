# RFC 7541 HPACK header blocks with a bounded dynamic table.
import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ./huffman.bend as Huff

# mode: 0 permits indexing, 1 is without indexing, 2 is never indexed.
type Field is Data:
  Field{name: String, value: String, mode: U32}

type State is Data:
  State{entries: List<&2, Field>, size: U32, capacity: U32, allowed: U32, pending: Maybe<&2, U32>, minimum: Maybe<&2, U32>}

def new(+max: U32) -> State:
  State{Nil{}, 0, max, max, None{}, None{}}

# RFC 7541 Appendix A, indexed from 1 to 61.
def static.entry(+index: U32) -> String & String:
  match index:
    case 1:
      (":authority", "")
    case 2:
      (":method", "GET")
    case 3:
      (":method", "POST")
    case 4:
      (":path", "/")
    case 5:
      (":path", "/index.html")
    case 6:
      (":scheme", "http")
    case 7:
      (":scheme", "https")
    case 8:
      (":status", "200")
    case 9:
      (":status", "204")
    case 10:
      (":status", "206")
    case 11:
      (":status", "304")
    case 12:
      (":status", "400")
    case 13:
      (":status", "404")
    case 14:
      (":status", "500")
    case 15:
      ("accept-charset", "")
    case 16:
      ("accept-encoding", "gzip, deflate")
    case 17:
      ("accept-language", "")
    case 18:
      ("accept-ranges", "")
    case 19:
      ("accept", "")
    case 20:
      ("access-control-allow-origin", "")
    case 21:
      ("age", "")
    case 22:
      ("allow", "")
    case 23:
      ("authorization", "")
    case 24:
      ("cache-control", "")
    case 25:
      ("content-disposition", "")
    case 26:
      ("content-encoding", "")
    case 27:
      ("content-language", "")
    case 28:
      ("content-length", "")
    case 29:
      ("content-location", "")
    case 30:
      ("content-range", "")
    case 31:
      ("content-type", "")
    case 32:
      ("cookie", "")
    case 33:
      ("date", "")
    case 34:
      ("etag", "")
    case 35:
      ("expect", "")
    case 36:
      ("expires", "")
    case 37:
      ("from", "")
    case 38:
      ("host", "")
    case 39:
      ("if-match", "")
    case 40:
      ("if-modified-since", "")
    case 41:
      ("if-none-match", "")
    case 42:
      ("if-range", "")
    case 43:
      ("if-unmodified-since", "")
    case 44:
      ("last-modified", "")
    case 45:
      ("link", "")
    case 46:
      ("location", "")
    case 47:
      ("max-forwards", "")
    case 48:
      ("proxy-authenticate", "")
    case 49:
      ("proxy-authorization", "")
    case 50:
      ("range", "")
    case 51:
      ("referer", "")
    case 52:
      ("refresh", "")
    case 53:
      ("retry-after", "")
    case 54:
      ("server", "")
    case 55:
      ("set-cookie", "")
    case 56:
      ("strict-transport-security", "")
    case 57:
      ("transfer-encoding", "")
    case 58:
      ("user-agent", "")
    case 59:
      ("vary", "")
    case 60:
      ("via", "")
    case 61:
      ("www-authenticate", "")
    case _:
      ("", "")

def static.field(entry: String & String) -> Field:
  (name, value) = entry
  Field{name, value, 0}

def static(index: U32) -> Field:
  static.field(static.entry(index))

type Cursor is Type:
  Cursor{bytes: Bytes.Bytes, at: U32, length: U32}

def take.of(r: Bytes.Bytes & Maybe<&2, U32>, +at: U32, +length: U32) -> Maybe<&1, Cursor & U32>:
  (b, m) = r
  match m:
    case None{}:
      None{}
    case Some{value}:
      Some{(Cursor{b, (at + 1 : U32), length}, value)}

def take(c: Cursor) -> Maybe<&1, Cursor & U32>:
  Cursor{b, +at, +length} = c
  take.of(Bytes.get(b, at), at, length)

def with_pair(-R: Type, r: Cursor & U32, k: Cursor -> U32 -> R) -> R:
  (cursor, value) = r
  k(cursor, value)

def with_taken(-R: Type, m: Maybe<&1, Cursor & U32>, k: Cursor -> U32 -> Maybe<&1, R>) -> Maybe<&1, R>:
  match m:
    case None{}:
      None{}
    case Some{pair}:
      with_pair(Maybe<&1, R>, pair, k)

def within(ok: Bool) -> Maybe<&1, Unit>:
  match ok:
    case True{}:
      Some{Unit{}}
    case False{}:
      None{}

def integer.done(n: Nat, cont: Bool, c: Cursor, +shift: U32, +value: U32) -> Maybe<&1, Cursor & U32>:
  match n cont:
    case 0n False{}:
      Some{(c, value)}
    case 0n True{}:
      None{}
    case 1n+p False{}:
      Some{(c, value)}
    case 1n+p True{}:
      with_taken(Cursor & U32, take(c), cursor => +byte =>
        do Maybe<&1, Cursor & U32>:
          +part: U32 = (byte .&. 127 : U32)
          unused: Unit <- within(U32.is_le(part, ((4294967295 - value : U32) >> U32.to_nat(shift) : U32)))
          integer.done(p, U32.is_ne((byte .&. 128 : U32), 0), cursor, (shift + 7 : U32), (value + (part << U32.to_nat(shift) : U32) : U32)))

def integer.more(full: Bool, c: Cursor, +value: U32) -> Maybe<&1, Cursor & U32>:
  match full:
    case True{}:
      integer.done(5n, True{}, c, 0, value)
    case False{}:
      Some{(c, value)}

def integer.after(+byte: U32, +mask: U32, c: Cursor) -> Maybe<&1, Cursor & U32>:
  +v = (byte .&. mask : U32)
  integer.more(U32.is_eq(v, mask), c, v)

def table.at(xs: List<&2, Field>, n: Nat) -> Maybe<&2, Field>:
  match xs n:
    case Nil{} _:
      None{}
    case Con{+field, tail} 0n:
      Some{field}
    case Con{field, tail} 1n+p:
      table.at(tail, p)


def indexed.static(valid: Bool, +i: U32) -> Maybe<&2, Field>:
  match valid:
    case True{}:
      Some{static(i)}
    case False{}:
      None{}
def indexed.choose(s: Bool, +i: U32, xs: List<&2, Field>) -> Maybe<&2, Field>:
  match s:
    case True{}:
      indexed.static(U32.is_ne(i, 0), i)
    case False{}:
      table.at(xs, U32.to_nat((i - 62 : U32)))
def indexed(+i: U32, st: State) -> Maybe<&2, Field>:
  State{entries, size, capacity, allowed, pending, minimum} = st
  indexed.choose(U32.is_le(i, 61), i, entries)

def literal.decoded(huff: Bool, b: Bytes.Bytes) -> Maybe<&2, String>:
  match huff:
    case True{}:
      Huff.decode(b)
    case False{}:
      Some{Bytes.to_string(b)}

def literal.result(m: Maybe<&2, String>, b: Bytes.Bytes, +at: U32, +count: U32, +length: U32) -> Maybe<&1, Cursor & String>:
  match m:
    case None{}:
      None{}
    case Some{text}:
      Some{(Cursor{b, (at + count : U32), length}, text)}

def literal.slice(r: Bytes.Bytes & Bytes.Bytes, huff: Bool, +at: U32, +count: U32, +length: U32) -> Maybe<&1, Cursor & String>:
  (b, part) = r
  literal.result(literal.decoded(huff, part), b, at, count, length)

def literal.fits(ok: Bool, huff: Bool, b: Bytes.Bytes, +at: U32, +count: U32, +length: U32) -> Maybe<&1, Cursor & String>:
  match ok:
    case False{}:
      None{}
    case True{}:
      literal.slice(Bytes.slice(b, at, count), huff, at, count, length)

def literal.bytes(huff: Bool, c: Cursor, +count: U32) -> Maybe<&1, Cursor & String>:
  Cursor{b, +at, +length} = c
  literal.fits(Bytes.fits(length, at, count), huff, b, at, count, length)

def literal.length(r: Maybe<&1, Cursor & U32>, huff: Bool) -> Maybe<&1, Cursor & String>:
  match r:
    case None{}: None{}
    case Some{(cursor, count)}: literal.bytes(huff, cursor, count)

def literal.first(r: Maybe<&1, Cursor & U32>) -> Maybe<&1, Cursor & String>:
  match r:
    case None{}: None{}
    case Some{(cursor, +first)}:
      literal.length(integer.after(first, 127, cursor), U32.is_ne((first .&. 128 : U32), 0))

def literal(c: Cursor) -> Maybe<&1, Cursor & String>:
  literal.first(take(c))

def field.count(s: String, +size: U32) -> U32:
  match s:
    case SNil{}: size
    case SCon{c, tail}: field.count(tail, (size + 1 : U32))

def field.size(f: Field) -> U32:
  Field{name, value, mode} = f
  field.count(value, field.count(name, 32))

def table.trim.go(xs: List<&2, Field>, +room: U32, keep: Bool, +acc: List<&2, Field>, +used: U32) -> List<&2, Field> & U32:
  match xs keep:
    case Nil{} _:
      (List.reverse(&2, Field, acc), used)
    case Con{field, tail} False{}:
      (List.reverse(&2, Field, acc), used)
    case Con{+field, tail} True{}:
      +cost = field.size(field)
      +fits = U32.is_le(cost, room)
      table.trim.go(tail, Bool.pick(U32, fits, (room - cost : U32), 0), fits,
        Bool.pick(List<&2, Field>, fits, Con{field, acc}, acc),
        Bool.pick(U32, fits, (used + cost : U32), used))

def table.trim(xs: List<&2, Field>, +capacity: U32) -> List<&2, Field> & U32:
  table.trim.go(xs, capacity, True{}, Nil{}, 0)

def table.trimmed(r: List<&2, Field> & U32, +capacity: U32, +allowed: U32, pending: Maybe<&2, U32>, minimum: Maybe<&2, U32>) -> State:
  (entries, size) = r
  State{entries, size, capacity, allowed, pending, minimum}

def table.keep(fits: Bool, field: Field, xs: List<&2, Field>, used: U32) -> List<&2, Field> & U32:
  match fits:
    case True{}: (Con{field, xs}, used)
    case False{}: (Nil{}, (used - field.size(field) : U32))

def table.restore(field: Field, room: U32, r: List<&2, Field> & U32) -> List<&2, Field> & U32:
  (xs, +used) = r
  table.keep(U32.is_le(used, room), field, xs, used)

# Entries are newest first. Walk back from the oldest, measuring only
# the fields we drop. The running size already includes the newer fields.
def table.evict(xs: List<&2, Field>, used: U32, +room: U32) -> List<&2, Field> & U32:
  match xs:
    case Nil{}: (Nil{}, used)
    case Con{field, tail}: table.restore(field, room, table.evict(tail, used, room))

def table.prepend(field: Field, cost: U32, r: List<&2, Field> & U32) -> List<&2, Field> & U32:
  (xs, used) = r
  (Con{field, xs}, (used + cost : U32))

def table.add(room: Bool, field: Field, +cost: U32, xs: List<&2, Field>, used: U32, +capacity: U32, allowed: U32, pending: Maybe<&2, U32>, minimum: Maybe<&2, U32>) -> State:
  match room:
    case True{}:
      State{Con{field, xs}, (used + cost : U32), capacity, allowed, pending, minimum}
    case False{}:
      table.trimmed(table.prepend(field, cost,
        table.evict(xs, used, (capacity - cost : U32))), capacity, allowed, pending, minimum)

def table.oversize(too_big: Bool, field: Field, +cost: U32, xs: List<&2, Field>, +used: U32, +capacity: U32, +allowed: U32, pending: Maybe<&2, U32>, minimum: Maybe<&2, U32>) -> State:
  match too_big:
    case True{}:
      State{Nil{}, 0, capacity, allowed, pending, minimum}
    case False{}:
      table.add(U32.is_le(used, (capacity - cost : U32)), field, cost, xs, used, capacity, allowed, pending, minimum)
def table.insert(+field: Field, st: State) -> State:
  State{xs, +used, +capacity, +allowed, pending, minimum} = st
  +cost = field.size(field)
  table.oversize(U32.is_gt(cost, capacity), field, cost, xs, used, capacity, allowed, pending, minimum)

def text.matches(exact: Bool, +n: String, +v: String, +name: String, +value: String) -> Bool:
  match exact:
    case True{}:
      Bool.and(String.eq(n, name), String.eq(v, value))
    case False{}:
      String.eq(n, name)

def field.matches(exact: Bool, f: Field, name: String, value: String) -> Bool:
  Field{n, v, mode} = f
  text.matches(exact, n, v, name, value)

def static.matches(exact: Bool, entry: String & String, name: String, value: String) -> Bool:
  (n, v) = entry
  text.matches(exact, n, v, name, value)

def find.static(n: Nat, hit: Bool, +exact: Bool, +i: U32, +name: String, +value: String, found: U32) -> U32:
  match n hit:
    case _ True{}:
      found
    case 0n False{}:
      0
    case 1n+p False{}:
      find.static(p, static.matches(exact, static.entry(i), name, value), exact, (i + 1 : U32), name, value, i)

def find.dynamic(xs: List<&2, Field>, hit: Bool, +exact: Bool, +i: U32, +name: String, +value: String, found: U32) -> U32:
  match xs hit:
    case _ True{}:
      found
    case Nil{} False{}:
      0
    case Con{field, tail} False{}:
      find.dynamic(tail, Bool.and(U32.is_ne(i, 0), field.matches(exact, field, name, value)), exact, (i + 1 : U32), name, value, i)

def find.in_dynamic(hit: Bool, exact: Bool, st: State, name: String, value: String, found: U32) -> U32:
  match hit:
    case True{}:
      found
    case False{}:
      State{entries, size, capacity, allowed, pending, minimum} = st
      find.dynamic(entries, False{}, exact, 62, name, value, 0)

def find.index(+exact: Bool, st: State, +name: String, +value: String) -> U32:
  +found = find.static(61n, False{}, exact, 1, name, value, 0)
  find.in_dynamic(U32.is_ne(found, 0), exact, st, name, value, found)

def limit.min(m: Maybe<&2, U32>, +n: U32) -> U32:
  match m:
    case None{}:
      n
    case Some{+old}:
      Bool.pick(U32, U32.is_lt(n, old), n, old)

def set_limit(+n: U32, st: State) -> State:
  State{entries, size, capacity, allowed, pending, minimum} = st
  State{entries, size, capacity, n, Some{n}, Some{limit.min(minimum, n)}}

def table.resize(+n: U32, st: State) -> State:
  State{entries, size, capacity, allowed, pending, minimum} = st
  table.trimmed(table.trim(entries, n), n, allowed, pending, minimum)

type Step is Type:
  Step{state: State, cursor: Cursor, field: Maybe<&2, Field>}

def name.indexed(m: Maybe<&2, Field>, c: Cursor) -> Maybe<&1, Cursor & String>:
  match m:
    case None{}:
      None{}
    case Some{Field{name, value, mode}}:
      Some{(c, name)}

def name.read.if(literal_name: Bool, +i: U32, st: State, c: Cursor) -> Maybe<&1, Cursor & String>:
  match literal_name:
    case True{}:
      literal(c)
    case False{}:
      name.indexed(indexed(i, st), c)

def name.read(+i: U32, st: State, c: Cursor) -> Maybe<&1, Cursor & String>:
  name.read.if(U32.is_eq(i, 0), i, st, c)

def decode.indexed.field(m: Maybe<&2, Field>, st: State, c: Cursor) -> Maybe<&1, Step>:
  match m:
    case None{}:
      None{}
    case Some{field}:
      Some{Step{st, c, Some{field}}}

def decode.indexed.read(r: Maybe<&1, Cursor & U32>, +st: State) -> Maybe<&1, Step>:
  match r:
    case None{}: None{}
    case Some{(cursor, index)}: decode.indexed.field(indexed(index, st), st, cursor)

def decode.indexed(first: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  decode.indexed.read(integer.after(first, 127, c), st)

def decode.literal.finish(insert: Bool, +field: Field, st: State, c: Cursor) -> Maybe<&1, Step>:
  match insert:
    case True{}:
      Some{Step{table.insert(field, st), c, Some{field}}}
    case False{}:
      Some{Step{st, c, Some{field}}}

def decode.literal.value(r: Maybe<&1, Cursor & String>, name: String, +mode: U32, st: State) -> Maybe<&1, Step>:
  match r:
    case None{}: None{}
    case Some{(cursor, value)}:
      decode.literal.finish(U32.is_eq(mode, 0), Field{name, value, mode}, st, cursor)

def decode.literal.name(r: Maybe<&1, Cursor & String>, mode: U32, st: State) -> Maybe<&1, Step>:
  match r:
    case None{}: None{}
    case Some{(cursor, name)}: decode.literal.value(literal(cursor), name, mode, st)

def decode.literal.index(r: Maybe<&1, Cursor & U32>, mode: U32, +st: State) -> Maybe<&1, Step>:
  match r:
    case None{}: None{}
    case Some{(cursor, index)}: decode.literal.name(name.read(index, st, cursor), mode, st)

def decode.literal(first: U32, mask: U32, mode: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  decode.literal.index(integer.after(first, mask, c), mode, st)

def decode.min(m: Maybe<&2, U32>, +n: U32) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{minimum}:
      U32.is_le(n, minimum)

def decode.updated.from(st: State, c: Cursor) -> Maybe<&1, Step>:
  State{entries, size, capacity, allowed, pending, minimum} = st
  Some{Step{State{entries, size, capacity, allowed, None{}, None{}}, c, None{}}}

def decode.updated(n: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  decode.updated.from(table.resize(n, st), c)

def decode.update.valid(valid: Bool, +n: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  match valid:
    case True{}:
      decode.updated(n, st, c)
    case False{}:
      None{}

def decode.update.value(+n: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  State{entries, size, capacity, +allowed, pending, +minimum} = st
  decode.update.valid(Bool.and(U32.is_le(n, allowed), decode.min(minimum, n)), n,
    State{entries, size, capacity, allowed, pending, minimum}, c)

def decode.update(+first: U32, st: State, c: Cursor, seen: Bool) -> Maybe<&1, Step>:
  do Maybe<&1, Step>:
    unused: Unit <- within(Bool.not(seen))
    with_taken(Step, integer.after(first, 31, c), cursor => size =>
      decode.update.value(size, st, cursor))

def decode.ready(st: State) -> Bool:
  State{entries, size, capacity, allowed, pending, minimum} = st
  Maybe.is_none(&2, U32, pending)

def decode.kind(+first: U32) -> U32:
  Bool.pick(U32, U32.is_ne((first .&. 128 : U32), 0), 0,
    Bool.pick(U32, U32.is_ne((first .&. 64 : U32), 0), 1,
      Bool.pick(U32, U32.is_ne((first .&. 32 : U32), 0), 2, 3)))

def decode.indexed.ready(ready: Bool, first: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  match ready:
    case False{}: None{}
    case True{}: decode.indexed(first, st, c)

def decode.literal.ready(ready: Bool, first: U32, mask: U32, mode: U32, st: State, c: Cursor) -> Maybe<&1, Step>:
  match ready:
    case False{}: None{}
    case True{}: decode.literal(first, mask, mode, st, c)

def decode.representation(kind: U32, +first: U32, c: Cursor, +st: State, seen: Bool) -> Maybe<&1, Step>:
  match kind:
    case 0: decode.indexed.ready(decode.ready(st), first, st, c)
    case 1: decode.literal.ready(decode.ready(st), first, 63, 0, st, c)
    case 2: decode.update(first, st, c, seen)
    case _:
      decode.literal.ready(decode.ready(st), first, 15, Bool.pick(U32, U32.is_ne((first .&. 16 : U32), 0), 2, 1), st, c)

def decode.first(r: Maybe<&1, Cursor & U32>, st: State, seen: Bool) -> Maybe<&1, Step>:
  match r:
    case None{}: None{}
    case Some{(cursor, +first)}: decode.representation(decode.kind(first), first, cursor, st, seen)

def decode.one(c: Cursor, st: State, seen: Bool) -> Maybe<&1, Step>:
  decode.first(take(c), st, seen)

type BlockStep is Type:
  BlockEnd{state: State}
  BlockRead{step: Maybe<&1, Step>}

def decode.next(ended: Bool, c: Cursor, st: State, seen: Bool) -> BlockStep:
  match ended:
    case True{}: BlockEnd{st}
    case False{}: BlockRead{decode.one(c, st, seen)}

def decode.loop(fuel: Nat, step: BlockStep, acc: List<&2, Field>, seen: Bool) -> Maybe<&1, State & List<&2, Field>>:
  match fuel step:
    case _ BlockEnd{st}:
      Some{(st, List.reverse(&2, Field, acc))}
    case 0n BlockRead{r}:
      None{}
    case 1n+p BlockRead{None{}}:
      None{}
    case 1n+p BlockRead{Some{Step{st, Cursor{bytes, +at, +len}, None{}}}}:
      +seen = seen
      decode.loop(p, decode.next(U32.is_eq(at, len), Cursor{bytes, at, len}, st, seen), acc, seen)
    case 1n+p BlockRead{Some{Step{st, Cursor{bytes, +at, +len}, Some{field}}}}:
      decode.loop(p, decode.next(U32.is_eq(at, len), Cursor{bytes, at, len}, st, True{}), Con{field, acc}, True{})

def decode.go(fuel: Nat, ended: Bool, c: Cursor, st: State, acc: List<&2, Field>, +seen: Bool) -> Maybe<&1, State & List<&2, Field>>:
  decode.loop(fuel, decode.next(ended, c, st, seen), acc, seen)

def decode(block: Bytes.Bytes, st: State) -> Maybe<&1, State & List<&2, Field>>:
  Bytes.Bytes{+length, buf} = block
  decode.go(1n+U32.to_nat(length), U32.is_eq(length, 0),
    Cursor{Bytes.Bytes{length, buf}, 0, length}, st, Nil{}, False{})

def integer.tail(n: Nat, +value: U32, active: Bool) -> String:
  match n active:
    case 0n _:
      SNil{}
    case 1n+p False{}:
      SNil{}
    case 1n+p True{}:
      SCon{Chr{((value .&. 127 : U32) .|. Bool.pick(U32, U32.is_ge(value, 128), 128, 0) : U32)},
        integer.tail(p, (value >> 7n : U32), U32.is_ge(value, 128))}

def integer.encoded(small: Bool, +prefix: U32, +mask: U32, +value: U32) -> Bytes.Bytes:
  match small:
    case True{}:
      Bytes.from_string(SCon{Chr{(prefix .|. value : U32)}, SNil{}})
    case False{}:
      Bytes.from_string(SCon{Chr{(prefix .|. mask : U32)},
        integer.tail(5n, (value - mask : U32), True{})})

def integer.encode(+prefix: U32, +mask: U32, +value: U32) -> Bytes.Bytes:
  integer.encoded(U32.is_lt(value, mask), prefix, mask, value)

def octets.valid(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+octet}, tail}:
      Bool.and(U32.is_le(octet, 255), octets.valid(tail))

def literal.raw(+s: String) -> Maybe<&1, Bytes.Bytes>:
  do Maybe<&1, Bytes.Bytes>:
    unused: Unit <- within(octets.valid(s))
    return Bytes.from_string(s)

def literal.pack(b: Bytes.Bytes, huff: Bool) -> Bytes.Bytes:
  Bytes.Bytes{+length, buf} = b
  Bytes.concat([integer.encode(Bool.pick(U32, huff, 128, 0), 127, length), Bytes.Bytes{length, buf}])

def literal.encode(huff: Bool, s: String) -> Maybe<&1, Bytes.Bytes>:
  match huff:
    case True{}:
      Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => literal.pack(b, True{}), Huff.encode(s))
    case False{}:
      Maybe.map(&1, Bytes.Bytes, Bytes.Bytes, b => literal.pack(b, False{}), literal.raw(s))

def name.parts.if(literal_name: Bool, huff: Bool, name: String) -> Maybe<&1, List<&1, Bytes.Bytes>>:
  match literal_name:
    case True{}:
      Maybe.map(&1, Bytes.Bytes, List<&1, Bytes.Bytes>, b => [b], literal.encode(huff, name))
    case False{}:
      Some{Nil{}}

def name.parts(+index: U32, huff: Bool, name: String) -> Maybe<&1, List<&1, Bytes.Bytes>>:
  name.parts.if(U32.is_eq(index, 0), huff, name)

def encode.literal.bytes(+index: U32, +prefix: U32, +mask: U32, +huff: Bool, name: String, value: String) -> Maybe<&1, Bytes.Bytes>:
  do Maybe<&1, Bytes.Bytes>:
    parts: List<&1, Bytes.Bytes> <- name.parts(index, huff, name)
    encoded: Bytes.Bytes <- literal.encode(huff, value)
    return Bytes.concat(Con{integer.encode(prefix, mask, index),
      List.append(&1, Bytes.Bytes, parts, [encoded])})

def encode.literal.done(insert: Bool, field: Field, st: State, b: Bytes.Bytes) -> Maybe<&1, State & Bytes.Bytes>:
  match insert:
    case True{}:
      Some{(table.insert(field, st), b)}
    case False{}:
      Some{(st, b)}

def encode.literal(+mode: U32, +name: String, +value: String, huff: Bool, +st: State) -> Maybe<&1, State & Bytes.Bytes>:
  +index = find.index(False{}, st, name, value)
  +prefix = Bool.pick(U32, U32.is_eq(mode, 0), 64, Bool.pick(U32, U32.is_eq(mode, 2), 16, 0))
  +mask = Bool.pick(U32, U32.is_eq(mode, 0), 63, 15)
  Maybe.bind(&1, Bytes.Bytes, State & Bytes.Bytes,
    encode.literal.bytes(index, prefix, mask, huff, name, value), b =>
      encode.literal.done(U32.is_eq(mode, 0), Field{name, value, mode}, st, b))

def encode.exact(found: Bool, +index: U32, +name: String, +value: String, huff: Bool, st: State) -> Maybe<&1, State & Bytes.Bytes>:
  match found:
    case True{}:
      Some{(st, integer.encode(128, 127, index))}
    case False{}:
      encode.literal(0, name, value, huff, st)

def encode.field(f: Field, huff: Bool, +st: State) -> Maybe<&1, State & Bytes.Bytes>:
  Field{+name, +value, mode} = f
  match mode:
    case 0:
      +index = find.index(True{}, st, name, value)
      encode.exact(U32.is_ne(index, 0), index, name, value, huff, st)
    case 1:
      encode.literal(1, name, value, huff, st)
    case 2:
      encode.literal(2, name, value, huff, st)
    case _:
      None{}


def encode.cleared(st: State, pieces: List<&1, Bytes.Bytes>) -> State & List<&1, Bytes.Bytes>:
  State{entries, size, capacity, allowed, pending, minimum} = st
  (State{entries, size, capacity, allowed, None{}, None{}}, pieces)

def encode.emit(smaller: Bool, +minimum: U32, +final: U32, st: State) -> State & List<&1, Bytes.Bytes>:
  match smaller:
    case True{}:
      encode.cleared(table.resize(final, table.resize(minimum, st)),
        [integer.encode(32, 31, minimum), integer.encode(32, 31, final)])
    case False{}:
      encode.cleared(table.resize(final, st), [integer.encode(32, 31, final)])

def encode.pending(m: Maybe<&2, U32>, minimum: Maybe<&2, U32>, st: State) -> State & List<&1, Bytes.Bytes>:
  match m:
    case None{}:
      (st, Nil{})
    case Some{+final}:
      +smallest = limit.min(minimum, final)
      encode.emit(U32.is_lt(smallest, final), smallest, final, st)

def encode.prepare(st: State) -> State & List<&1, Bytes.Bytes>:
  State{entries, size, capacity, allowed, +pending, +minimum} = st
  encode.pending(pending, minimum, State{entries, size, capacity, allowed, pending, minimum})

def with_encoded(-R: Type, r: State & Bytes.Bytes, k: State -> Bytes.Bytes -> R) -> R:
  (st, bytes) = r
  k(st, bytes)

def encode.go(xs: List<&2, Field>, +huff: Bool, st: State, acc: List<&1, Bytes.Bytes>) -> Maybe<&1, State & List<&1, Bytes.Bytes>>:
  match xs:
    case Nil{}:
      Some{(st, acc)}
    case Con{field, tail}:
      Maybe.bind(&1, State & Bytes.Bytes, State & List<&1, Bytes.Bytes>, encode.field(field, huff, st), pair =>
        with_encoded(Maybe<&1, State & List<&1, Bytes.Bytes>>, pair, state => bytes =>
          encode.go(tail, huff, state, Con{bytes, acc})))

def encode.finish(r: State & List<&1, Bytes.Bytes>) -> State & Bytes.Bytes:
  (st, pieces) = r
  (st, Bytes.concat(List.reverse(&1, Bytes.Bytes, pieces)))

def encode.from(r: State & List<&1, Bytes.Bytes>, fields: List<&2, Field>, huff: Bool) -> Maybe<&1, State & Bytes.Bytes>:
  (st, updates) = r
  Maybe.map(&1, State & List<&1, Bytes.Bytes>, State & Bytes.Bytes, encode.finish,
    encode.go(fields, huff, st, List.reverse(&1, Bytes.Bytes, updates)))

def encode(fields: List<&2, Field>, huff: Bool, st: State) -> Maybe<&1, State & Bytes.Bytes>:
  encode.from(encode.prepare(st), fields, huff)

