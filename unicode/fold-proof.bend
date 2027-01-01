import Base
import ./unicode.bend as U
import ./tables.bend as T

# Every code point of s is a fixed point of the shipped full folding table.
def fixed(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{+c}, t}:
      {T.fold(c) == SCon{Chr{c}, SNil{}} : String} & fixed(t)

def reverse_fixed(s: String, +acc: String, h: fixed(s), a: fixed(acc)) -> fixed(String.reverse.go(s, acc)):
  match s:
    case SNil{}:
      a
    case SCon{Chr{+c}, t}:
      (head, tail) = h
      reverse_fixed(t, SCon{Chr{c}, acc}, tail, (head, a))

def folded_fixed(~output: @+c: U32 -> fixed(T.fold(c)), s: String, +acc: String, a: fixed(acc)) -> fixed(U.fold.go(s, acc)):
  match s:
    case SNil{}:
      reverse_fixed(acc, "", a, Unit{})
    case SCon{Chr{+c}, t}:
      folded_fixed(~output, t, String.reverse.go(T.fold(c), acc), reverse_fixed(T.fold(c), acc, output(c), a))

def unchanged(+s: String, +acc: String, h: fixed(s)) -> {U.fold.go(s, acc) == String.reverse.go(acc, s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (head, tail) = h
      %Equal.sym(String, T.fold(c), SCon{Chr{c}, SNil{}}, head) :
        {U.fold.go(t, String.reverse.go(_, acc)) == String.reverse.go(acc, SCon{Chr{c}, t}) : String}
      unchanged(t, SCon{Chr{c}, acc}, tail)

def idempotent(~output: @+c: U32 -> fixed(T.fold(c)), +s: String) -> {U.fold(U.fold(s)) == U.fold(s) : String}:
  unchanged(U.fold(s), "", folded_fixed(~output, s, "", Unit{}))

# A generated leaf is either a literal fixed string or the identity fallback.
# The latter needs no theorem about table coverage: its result is itself the
# equality witness when the complete lookup selects it.
type Leaf<-c: U32, -s: String> is Type:
  Identity{same: {s == SCon{Chr{c}, SNil{}} : String}}
  Stable{points: fixed(s)}

def seal(+c: U32, p: Leaf<c, T.fold(c)>) -> fixed(T.fold(c)):
  match p:
    case Identity{+same}:
      %Equal.sym(String, T.fold(c), SCon{Chr{c}, SNil{}}, same) : fixed(_)
      (same, Unit{})
    case Stable{points}:
      points
