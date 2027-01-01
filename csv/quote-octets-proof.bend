import Base
import ./concat-strings-proof.bend as Count
import ./roundtrip-model.bend as M
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local

def Octets(+s: String) -> Data:
  {Packed.mask(s) == s : String}

def head(s: String) -> U32:
  match s:
    case SNil{}: 0
    case SCon{Chr{+c}, _}: c

def tail(s: String) -> String:
  match s:
    case SNil{}: SNil{}
    case SCon{_, t}: t

def head.ok(+c: U32, +t: String, h: Octets(SCon{Chr{c}, t})) -> {Local.b8(c) == c : U32}:
  Equal.cong(String, U32, head, Packed.mask(SCon{Chr{c}, t}), SCon{Chr{c}, t}, h)

def tail.ok(+c: U32, +t: String, h: Octets(SCon{Chr{c}, t})) -> Octets(t):
  Equal.cong(String, String, tail, Packed.mask(SCon{Chr{c}, t}), SCon{Chr{c}, t}, h)

def cons(+c: U32, +t: String, h: {Local.b8(c) == c : U32}, r: Octets(t)) -> Octets(SCon{Chr{c}, t}):
  %Equal.sym(U32, Local.b8(c), c, h) : {SCon{Chr{_}, Packed.mask(t)} == SCon{Chr{c}, t} : String}
  Equal.cong(String, String, x => SCon{Chr{c}, x}, Packed.mask(t), t, r)

def append(+s: String, +t: String, +a: Octets(s), b: Octets(t)) -> Octets(s ++ t):
  match s:
    case SNil{}: b
    case SCon{Chr{+c}, +rest}: cons(c, rest ++ t, head.ok(c, rest, a), append(rest, t, tail.ok(c, rest, a), b))

def push(+c: U32, +xs: List<&2, String>, h: {Local.b8(c) == c : U32}, got: Count.OctetPieces(xs)) -> Count.OctetPieces(M.push(c, xs)):
  match xs:
    case Nil{}: (cons(c, SNil{}, h, {==}), Unit{})
    case Con{+x, +rest}:
      (a, b) = got
      (cons(c, x, h, a), b)

def cut(quote: Bool, +c: U32, +xs: List<&2, String>, h: {Local.b8(c) == c : U32}, got: Count.OctetPieces(xs)) -> Count.OctetPieces(M.cut(quote, c, xs)):
  match quote:
    case True{}: ({==}, got)
    case False{}: push(c, xs, h, got)

def chunks(+s: String, +h: Octets(s)) -> Count.OctetPieces(M.chunks(s)):
  match s:
    case SNil{}: ({==}, Unit{})
    case SCon{Chr{+c}, +t}: cut(U32.is_eq(c, 34), c, M.chunks(t), head.ok(c, t, h), chunks(t, tail.ok(c, t, h)))

def join.rest(+sep: String, +xs: List<&2, String>, +z: String, +mark: Octets(sep), got: Count.OctetPieces(xs), suffix: Octets(z)) ->
  Octets(M.join.rest(sep, xs, z)):
  match xs:
    case Nil{}: suffix
    case Con{+x, +rest}:
      (h, t) = got
      append(sep, x ++ M.join.rest(sep, rest, z), mark, append(x, M.join.rest(sep, rest, z), h, join.rest(sep, rest, z, mark, t, suffix)))

def join(+sep: String, +xs: List<&2, String>, +z: String, mark: Octets(sep), got: Count.OctetPieces(xs), suffix: Octets(z)) ->
  Octets(M.join(sep, xs, z)):
  match xs:
    case Nil{}: suffix
    case Con{+x, +rest}:
      (h, t) = got
      append(x, M.join.rest(sep, rest, z), h, join.rest(sep, rest, z, mark, t, suffix))
