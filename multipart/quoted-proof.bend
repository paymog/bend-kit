import Base
import ./multipart.bend as Mp

def Plain(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}:
      {U32.is_eq(c, 34) == False{} : Bool} & {U32.is_eq(c, 92) == False{} : Bool} & Plain(tail)

def NoSlash(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}: {U32.is_eq(c, 92) == False{} : Bool} & NoSlash(tail)

def prepend(q: Bool, r: Bool, l: Bool, +c: U32, +tail: String, eq: {U32.is_eq(c, 34) == q : Bool}, slash: {U32.is_eq(c, 92) == False{} : Bool},
    h: Plain(tail)) -> Plain(Bool.pick(String, q, "%22", Bool.pick(String, r, "%0D", Bool.pick(String, l, "%0A", SCon{Chr{c}, SNil{}}))) ++ tail):
  match q r l:
    case True{} _ _: ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case False{} True{} _: ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case False{} False{} True{}: ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, h))))))
    case False{} False{} False{}: (eq, (slash, h))

def escaped(s: String, h: NoSlash(s)) -> Plain(Mp.esc(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +tail}:
      (slash, rest) = h
      prepend(U32.is_eq(c, 34), U32.is_eq(c, 13), U32.is_eq(c, 10), c, Mp.esc(tail), {==}, slash, escaped(tail, rest))

def scanner(eq: Bool, semi: Bool, ws: Bool, +key: String, +value: String, +acc: List<&2, Mp.Param>, +c: U32) ->
    {Mp.params.step(Mp.PS{Mp.PQuo{}, key, value, acc}, Bool.pick(Mp.Cls, eq, Mp.CEq{}, Bool.pick(Mp.Cls, semi, Mp.CSemi{}, Bool.pick(Mp.Cls, ws, Mp.CSp{}, Mp.COther{}))), c) ==
      Mp.PS{Mp.PQuo{}, key, SCon{Chr{c}, value}, acc} : Mp.PS}:
  match eq semi ws:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def literal_step(+c: U32, +key: String, +value: String, +acc: List<&2, Mp.Param>,
    quote: {U32.is_eq(c, 34) == False{} : Bool}, slash: {U32.is_eq(c, 92) == False{} : Bool}) ->
    {Mp.params.step(Mp.PS{Mp.PQuo{}, key, value, acc}, Mp.cls(c), c) == Mp.PS{Mp.PQuo{}, key, SCon{Chr{c}, value}, acc} : Mp.PS}:
  +eq = U32.is_eq(c, 61)
  +semi = U32.is_eq(c, 59)
  +ws = Bool.or(U32.is_eq(c, 32), U32.is_eq(c, 9))
  +space = Bool.pick(Mp.Cls, ws, Mp.CSp{}, Mp.COther{})
  +st : Mp.PS = Mp.PS{Mp.PQuo{}, key, value, acc}
  %Equal.sym(Bool, U32.is_eq(c, 34), False{}, quote) :
    {Mp.params.step(st, Bool.pick(Mp.Cls, eq, Mp.CEq{}, Bool.pick(Mp.Cls, semi, Mp.CSemi{}, Bool.pick(Mp.Cls, _, Mp.CQuote{}, Bool.pick(Mp.Cls, U32.is_eq(c, 92), Mp.CSlash{}, space)))), c) == Mp.PS{Mp.PQuo{}, key, SCon{Chr{c}, value}, acc} : Mp.PS}
  %Equal.sym(Bool, U32.is_eq(c, 92), False{}, slash) :
    {Mp.params.step(st, Bool.pick(Mp.Cls, eq, Mp.CEq{}, Bool.pick(Mp.Cls, semi, Mp.CSemi{}, Bool.pick(Mp.Cls, _, Mp.CSlash{}, space))), c) == Mp.PS{Mp.PQuo{}, key, SCon{Chr{c}, value}, acc} : Mp.PS}
  scanner(eq, semi, ws, key, value, acc, c)

# No quote or backslash in the encoded span can take the parser out of PQuo.
def go(s: String, +more: String, +key: String, +value: String, +acc: List<&2, Mp.Param>, h: Plain(s)) ->
    {Mp.params.go(s ++ more, Mp.PS{Mp.PQuo{}, key, value, acc}) == Mp.params.go(more, Mp.PS{Mp.PQuo{}, key, String.reverse.go(s, value), acc}) : Mp.PS}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +tail}:
      (quote, (slash, rest)) = h
      %Equal.sym(Mp.PS, Mp.params.step(Mp.PS{Mp.PQuo{}, key, value, acc}, Mp.cls(c), c), Mp.PS{Mp.PQuo{}, key, SCon{Chr{c}, value}, acc}, literal_step(c, key, value, acc, quote, slash)) :
        {Mp.params.go(tail ++ more, _) == Mp.params.go(more, Mp.PS{Mp.PQuo{}, key, String.reverse.go(tail, SCon{Chr{c}, value}), acc}) : Mp.PS}
      go(tail, more, key, SCon{Chr{c}, value}, acc, rest)
