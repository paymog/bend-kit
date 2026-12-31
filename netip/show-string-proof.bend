import Base
import ./netip.bend as Netip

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

def digits(s: String, f: Netip.Field) -> Netip.Field:
  match s:
    case SNil{}:
      f
    case SCon{Chr{c}, t}:
      digits(t, Netip.digit(f, c))

def field(s: String) -> Netip.Field:
  digits(s, Netip.Blank{})

def next(+st: Netip.State, +f: Netip.Field, +c: U32, a: {U32.is_eq(c, 46) == False{} : Bool},
  b: {U32.is_eq(c, 47) == False{} : Bool}, d: {U32.is_eq(c, 58) == False{} : Bool}) ->
  {Netip.next((st, f), c) == (st, Netip.digit(f, c)) : Netip.Cursor()}:
  %Equal.sym(Bool, U32.is_eq(c, 46), False{}, a) : {Netip.step(st, f, c, _, U32.is_eq(c, 47), U32.is_eq(c, 58)) == (st, Netip.digit(f, c)) : Netip.Cursor()}
  %Equal.sym(Bool, U32.is_eq(c, 47), False{}, b) : {Netip.step(st, f, c, False{}, _, U32.is_eq(c, 58)) == (st, Netip.digit(f, c)) : Netip.Cursor()}
  %Equal.sym(Bool, U32.is_eq(c, 58), False{}, d) : {Netip.step(st, f, c, False{}, False{}, _) == (st, Netip.digit(f, c)) : Netip.Cursor()}
  {==}

def scan(+s: String, +st: Netip.State, +f: Netip.Field, a: Clean(Chr{46}, s), b: Clean(Chr{47}, s), d: Clean(Chr{58}, s)) ->
  {Netip.scan(s, (st, f)) == (st, digits(s, f)) : Netip.Cursor()}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (ha, ta) = a
      (hb, tb) = b
      (hd, td) = d
      %Equal.sym(Netip.Cursor(), Netip.next((st, f), c), (st, Netip.digit(f, c)), next(st, f, c, ha, hb, hd)) :
        {Netip.scan(t, _) == (st, digits(t, Netip.digit(f, c))) : Netip.Cursor()}
      scan(t, st, Netip.digit(f, c), ta, tb, td)

def append.scan(+s: String, +t: String, +u: Netip.Cursor()) ->
  {Netip.scan(s ++ t, u) == Netip.scan(t, Netip.scan(s, u)) : Netip.Cursor()}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +xs}:
      append.scan(xs, t, Netip.next(u, c))

def followed(+s: String, +t: String, +u: Netip.Cursor(), +v: Netip.Cursor(),
  e: {Netip.scan(s, u) == v : Netip.Cursor()}) ->
  {Netip.scan(s ++ t, u) == Netip.scan(t, v) : Netip.Cursor()}:
  %Equal.sym(Netip.Cursor(), Netip.scan(s ++ t, u), Netip.scan(t, Netip.scan(s, u)), append.scan(s, t, u)) :
    {_ == Netip.scan(t, v) : Netip.Cursor()}
  Equal.cong(Netip.Cursor(), Netip.Cursor(), x => Netip.scan(t, x), Netip.scan(s, u), v, e)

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


