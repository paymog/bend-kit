import Base
import ./hpack.bend as Hp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def name.hit(+i: U32, +huff: Bool, +name: String, nonzero: {U32.is_eq(i, 0) == False{} : Bool}) ->
    {Hp.name.parts(i, huff, name) == Some{Nil{}} : Maybe<&1, List<&1, Bytes.Bytes>>}:
  %Equal.sym(Bool, U32.is_eq(i, 0), False{}, nonzero) : {Hp.name.parts.if(_, huff, name) == Some{Nil{}} : Maybe<&1, List<&1, Bytes.Bytes>>}
  {==}

def name.miss(+huff: Bool, +name: String, -b: Bytes.Bytes, eq: {Hp.literal.encode(huff, name) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Hp.name.parts(0, huff, name) == Some{[b]} : Maybe<&1, List<&1, Bytes.Bytes>>}:
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Hp.literal.encode(huff, name), Some{b}, eq) :
    {Maybe.map(&1, Bytes.Bytes, List<&1, Bytes.Bytes>, b => [b], _) == Some{[b]} : Maybe<&1, List<&1, Bytes.Bytes>>}
  {==}

def literal.bytes(+i: U32, +prefix: U32, +mask: U32, +huff: Bool, +name: String, +value: String, -part: List<&1, Bytes.Bytes>, -b: Bytes.Bytes,
    found: {Hp.name.parts(i, huff, name) == Some{part} : Maybe<&1, List<&1, Bytes.Bytes>>},
    encoded: {Hp.literal.encode(huff, value) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Hp.encode.literal.bytes(i, prefix, mask, huff, name, value) ==
      Some{Bytes.concat(Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, part, [b])})} : Maybe<&1, Bytes.Bytes>}:
  %Equal.sym(Maybe<&1, List<&1, Bytes.Bytes>>, Hp.name.parts(i, huff, name), Some{part}, found) :
    {Maybe.bind(&1, List<&1, Bytes.Bytes>, Bytes.Bytes, _, parts =>
      Maybe.bind(&1, Bytes.Bytes, Bytes.Bytes, Hp.literal.encode(huff, value), v =>
        Some{Bytes.concat(Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, parts, [v])})})) ==
      Some{Bytes.concat(Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, part, [b])})} : Maybe<&1, Bytes.Bytes>}
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Hp.literal.encode(huff, value), Some{b}, encoded) :
    {Maybe.bind(&1, Bytes.Bytes, Bytes.Bytes, _, v =>
      Some{Bytes.concat(Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, part, [v])})}) ==
      Some{Bytes.concat(Con{Hp.integer.encode(prefix, mask, i), List.append(&1, Bytes.Bytes, part, [b])})} : Maybe<&1, Bytes.Bytes>}
  {==}

def prefix(+mode: U32) -> U32:
  Bool.pick(U32, U32.is_eq(mode, 0), 64, Bool.pick(U32, U32.is_eq(mode, 2), 16, 0))

def mask(+mode: U32) -> U32:
  Bool.pick(U32, U32.is_eq(mode, 0), 63, 15)

def literal(+mode: U32, +n: String, +v: String, +huff: Bool, +st: Hp.State, -b: Bytes.Bytes,
    bytes: {Hp.encode.literal.bytes(Hp.find.index(False{}, st, n, v), prefix(mode), mask(mode), huff, n, v) == Some{b} : Maybe<&1, Bytes.Bytes>}) ->
    {Hp.encode.literal(mode, n, v, huff, st) == Hp.encode.literal.done(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, b) : Maybe<&1, Hp.State & Bytes.Bytes>}:
  %Equal.sym(Maybe<&1, Bytes.Bytes>, Hp.encode.literal.bytes(Hp.find.index(False{}, st, n, v), prefix(mode), mask(mode), huff, n, v), Some{b}, bytes) :
    {Maybe.bind(&1, Bytes.Bytes, Hp.State & Bytes.Bytes, _, data => Hp.encode.literal.done(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, data)) ==
      Hp.encode.literal.done(U32.is_eq(mode, 0), Hp.Field{n, v, mode}, st, b) : Maybe<&1, Hp.State & Bytes.Bytes>}
  {==}

def exact.hit(+n: String, +v: String, +huff: Bool, +st: Hp.State,
    found: {U32.is_ne(Hp.find.index(True{}, st, n, v), 0) == True{} : Bool}) ->
    {Hp.encode.field(Hp.Field{n, v, 0}, huff, st) == Some{(st, Hp.integer.encode(128, 127, Hp.find.index(True{}, st, n, v)))} : Maybe<&1, Hp.State & Bytes.Bytes>}:
  +i = Hp.find.index(True{}, st, n, v)
  %Equal.sym(Bool, U32.is_ne(i, 0), True{}, found) :
    {Hp.encode.exact(_, i, n, v, huff, st) == Some{(st, Hp.integer.encode(128, 127, i))} : Maybe<&1, Hp.State & Bytes.Bytes>}
  {==}

def exact.miss(+n: String, +v: String, +huff: Bool, +st: Hp.State,
    absent: {Hp.find.index(True{}, st, n, v) == 0 : U32}) ->
    {Hp.encode.field(Hp.Field{n, v, 0}, huff, st) == Hp.encode.literal(0, n, v, huff, st) : Maybe<&1, Hp.State & Bytes.Bytes>}:
  +i = Hp.find.index(True{}, st, n, v)
  %Equal.sym(U32, i, 0, absent) :
    {Hp.encode.exact(U32.is_ne(_, 0), i, n, v, huff, st) == Hp.encode.literal(0, n, v, huff, st) : Maybe<&1, Hp.State & Bytes.Bytes>}
  {==}
