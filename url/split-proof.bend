import Base
import ../netip/show-string-proof.bend as S

def split.push.clean(+h: Char, +sep: Char, +t: String, +fields: List<&2, String>,
  hcut: {Char.is_eq(h, sep) == False{} : Bool}, e: {String.split(t, sep) == fields : List<&2, String>}) ->
  {String.split(SCon{h, t}, sep) == String.split.push(h, fields) : List<&2, String>}:
  %Equal.sym(Bool, Char.is_eq(h, sep), False{}, hcut) :
    {String.split.fin(h, String.split(t, sep), _) == String.split.push(h, fields) : List<&2, String>}
  Equal.cong(List<&2, String>, List<&2, String>, ps => String.split.push(h, ps), String.split(t, sep), fields, e)

def split.one(+sep: Char, +x: String, cx: S.Clean(sep, x)) -> {String.split(x, sep) == [x] : List<&2, String>}:
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      (ok, rest) = cx
      split.push.clean(h, sep, t, [t], ok, split.one(sep, t, rest))

def split.field(+sep: Char, +x: String, +y: String, +fields: List<&2, String>, cx: S.Clean(sep, x),
  cut: {Char.is_eq(sep, sep) == True{} : Bool}, e: {String.split(y, sep) == fields : List<&2, String>}) ->
  {String.split(String.append(x, SCon{sep, y}), sep) == x <> fields : List<&2, String>}:
  match x:
    case SNil{}:
      %Equal.sym(Bool, Char.is_eq(sep, sep), True{}, cut) :
        {String.split.fin(sep, String.split(y, sep), _) == SNil{} <> fields : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, ps => SNil{} <> ps, String.split(y, sep), fields, e)
    case SCon{+h, +t}:
      (ok, rest) = cx
      split.push.clean(h, sep, String.append(t, SCon{sep, y}), t <> fields, ok, split.field(sep, t, y, fields, rest, cut, e))

def starts.char(+sep: Char, +h: Char, +t: String, eq: Bool, e: {Char.is_eq(h, sep) == eq : Bool}) ->
  {String.starts_with(SCon{h, t}, SCon{sep, SNil{}}) == eq : Bool}:
  match eq:
    case True{}:
      Equal.cong(Bool, Bool, b => String.starts_with.go.if(SNil{}, t, b), Char.is_eq(h, sep), True{}, e)
    case False{}:
      Equal.cong(Bool, Bool, b => String.starts_with.go.if(SNil{}, t, b), Char.is_eq(h, sep), False{}, e)
