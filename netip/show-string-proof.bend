import Base

def Clean(+sep: Char, text: String) -> Data:
  match text:
    case SNil{}:
      Unit
    case SCon{+h, t}:
      +Sigma<{Char.is_eq(h, sep) == False{} : Bool}, _ => Clean(sep, t)>

def append.clean(+sep: Char, +x: String, +y: String, cx: Clean(sep, x), cy: Clean(sep, y)) -> Clean(sep, String.append(x, y)):
  match x:
    case SNil{}:
      cy
    case SCon{+h, +t}:
      (ok, rest) = cx
      (ok, append.clean(sep, t, y, rest, cy))

def split.push.clean(+h: Char, +sep: Char, +t: String, +fields: List<&2, String>,
  hcut: {Char.is_eq(h, sep) == False{} : Bool}, e: {String.split(t, sep) == fields : List<&2, String>}) ->
  {String.split(SCon{h, t}, sep) == String.split.push(h, fields) : List<&2, String>}:
  %Equal.sym(Bool, Char.is_eq(h, sep), False{}, hcut) :
    {String.split.fin(h, String.split(t, sep), _) == String.split.push(h, fields) : List<&2, String>}
  Equal.cong(List<&2, String>, List<&2, String>, ps => String.split.push(h, ps), String.split(t, sep), fields, e)

def split.one(+sep: Char, +x: String, cx: Clean(sep, x)) -> {String.split(x, sep) == [x] : List<&2, String>}:
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      (ok, rest) = cx
      split.push.clean(h, sep, t, [t], ok, split.one(sep, t, rest))

def split.field(+sep: Char, +x: String, +y: String, +fields: List<&2, String>, cx: Clean(sep, x),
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

def append.assoc(+a: String, +b: String, +c: String) -> {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, s => SCon{h, s}, String.append(String.append(t, b), c), String.append(t, String.append(b, c)), append.assoc(t, b, c))

def append.nil(+a: String) -> {String.append(a, SNil{}) == a : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, s => SCon{h, s}, String.append(t, SNil{}), t, append.nil(t))

def starts.char(+sep: Char, +h: Char, +t: String, eq: Bool, e: {Char.is_eq(h, sep) == eq : Bool}) ->
  {String.starts_with(SCon{h, t}, SCon{sep, SNil{}}) == eq : Bool}:
  match eq:
    case True{}:
      Equal.cong(Bool, Bool, b => String.starts_with.go.if(SNil{}, t, b), Char.is_eq(h, sep), True{}, e)
    case False{}:
      Equal.cong(Bool, Bool, b => String.starts_with.go.if(SNil{}, t, b), Char.is_eq(h, sep), False{}, e)

def contains.head(+sep: Char, +h: Char, +t: String, e: {Char.is_eq(h, sep) == True{} : Bool}) ->
  {String.contains(SCon{h, t}, SCon{sep, SNil{}}) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => String.contains.if(t, SCon{sep, SNil{}}, b),
    String.starts_with(SCon{h, t}, SCon{sep, SNil{}}), True{}, starts.char(sep, h, t, True{}, e))

def contains.skip(+sep: Char, +h: Char, +t: String, e: {Char.is_eq(h, sep) == False{} : Bool}) ->
  {String.contains(SCon{h, t}, SCon{sep, SNil{}}) == String.contains(t, SCon{sep, SNil{}}) : Bool}:
  Equal.cong(Bool, Bool, b => String.contains.if(t, SCon{sep, SNil{}}, b),
    String.starts_with(SCon{h, t}, SCon{sep, SNil{}}), False{}, starts.char(sep, h, t, False{}, e))

def contains.none(+sep: Char, +s: String, h: Clean(sep, s)) -> {String.contains(s, SCon{sep, SNil{}}) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      (hc, tail) = h
      +p : String = SCon{sep, SNil{}}
      Equal.trans(Bool, String.contains(SCon{c, t}, p), String.contains(t, p), False{}, contains.skip(sep, c, t, hc), contains.none(sep, t, tail))

def contains.delimited(+sep: Char, +x: String, +y: String, h: Clean(sep, x), eq: {Char.is_eq(sep, sep) == True{} : Bool}) ->
  {String.contains(String.append(x, SCon{sep, y}), SCon{sep, SNil{}}) == True{} : Bool}:
  match x:
    case SNil{}:
      contains.head(sep, sep, y, eq)
    case SCon{+c, +t}:
      (hc, tail) = h
      +p : String = SCon{sep, SNil{}}
      +rest = String.append(t, SCon{sep, y})
      Equal.trans(Bool, String.contains(SCon{c, rest}, p), String.contains(rest, p), True{},
        contains.skip(sep, c, rest, hc), contains.delimited(sep, t, y, tail, eq))
