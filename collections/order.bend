# Order: comparators for OMap, List.sort, and other templates that take ~cmp.
import Base

# c is the order of the characters before a and b; the first difference decides.
def string.go(a: String, b: String, c: Cmp) -> Cmp:
  match a b c:
    case _ _ LT{}:
      LT{}
    case _ _ GT{}:
      GT{}
    case SNil{} SNil{} EQ{}:
      EQ{}
    case SNil{} SCon{h, t} EQ{}:
      LT{}
    case SCon{h, t} SNil{} EQ{}:
      GT{}
    case SCon{Chr{+x}, s} SCon{Chr{+y}, t} EQ{}:
      string.go(s, t, U32.cmp(x, y))

# Strings in code-point order, a prefix before its extensions. String.order gives
# the same answers, but it rebuilds both strings on every call.
def string(a: String, b: String) -> Cmp:
  string.go(a, b, EQ{})
