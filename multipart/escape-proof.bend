import Base
import ./multipart.bend as Mp
import ../bytes/append-proof.bend as Packed

def Literal(+s: String) -> Type:
  {String.starts_with(s, "22%") == False{} : Bool} &
  {String.starts_with(s, "D0%") == False{} : Bool} &
  {String.starts_with(s, "A0%") == False{} : Bool}

# Check each raw three-character window for aliases of an escaped character.
# The accumulator is reversed, as in the shipped unescaper.
def Unambiguous(s: String, +a: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{c, t}: Literal(SCon{c, a}) & Unambiguous(t, SCon{c, a})

def keep(+s: String, h: Literal(s)) -> {Mp.unesc.fix(s) == s : String}:
  (quote, (cr, lf)) = h
  %Equal.sym(Bool, String.starts_with(s, "22%"), False{}, quote) :
    {Bool.pick(String, _, SCon{Chr{34}, String.drop(s, 3n)}, Bool.pick(String, String.starts_with(s, "D0%"), SCon{Chr{13}, String.drop(s, 3n)}, Bool.pick(String, String.starts_with(s, "A0%"), SCon{Chr{10}, String.drop(s, 3n)}, s))) == s : String}
  %Equal.sym(Bool, String.starts_with(s, "D0%"), False{}, cr) :
    {Bool.pick(String, _, SCon{Chr{13}, String.drop(s, 3n)}, Bool.pick(String, String.starts_with(s, "A0%"), SCon{Chr{10}, String.drop(s, 3n)}, s)) == s : String}
  %Equal.sym(Bool, String.starts_with(s, "A0%"), False{}, lf) : {Bool.pick(String, _, SCon{Chr{10}, String.drop(s, 3n)}, s) == s : String}
  {==}

def drop_zero(s: String) -> {String.drop(s, 0n) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{c, t}: {==}

def esc_one(q: Bool, r: Bool, l: Bool, +c: U32) -> String:
  Bool.pick(String, q, "%22", Bool.pick(String, r, "%0D", Bool.pick(String, l, "%0A", SCon{Chr{c}, SNil{}})))

def folded(q: Bool, r: Bool, l: Bool, +c: U32, +s: String, +a: String,
    qe: {U32.is_eq(c, 34) == q : Bool}, re: {U32.is_eq(c, 13) == r : Bool}, le: {U32.is_eq(c, 10) == l : Bool},
    h: Literal(SCon{Chr{c}, a})) -> {Mp.unesc.go(esc_one(q, r, l, c) ++ s, a) == Mp.unesc.go(s, SCon{Chr{c}, a}) : String}:
  match q r l:
    case True{} _ _:
      %Equal.sym(U32, c, 34, Packed.u32_eq_true(c, 34, qe)) :
        {Mp.unesc.go("%22" ++ s, a) == Mp.unesc.go(s, SCon{Chr{_}, a}) : String}
      %drop_zero(a) : {Mp.unesc.go(s, SCon{Chr{34}, String.drop(a, 0n)}) == Mp.unesc.go(s, SCon{Chr{34}, _}) : String}
      {==}
    case False{} True{} _:
      %Equal.sym(U32, c, 13, Packed.u32_eq_true(c, 13, re)) :
        {Mp.unesc.go("%0D" ++ s, a) == Mp.unesc.go(s, SCon{Chr{_}, a}) : String}
      %drop_zero(a) : {Mp.unesc.go(s, SCon{Chr{13}, String.drop(a, 0n)}) == Mp.unesc.go(s, SCon{Chr{13}, _}) : String}
      {==}
    case False{} False{} True{}:
      %Equal.sym(U32, c, 10, Packed.u32_eq_true(c, 10, le)) :
        {Mp.unesc.go("%0A" ++ s, a) == Mp.unesc.go(s, SCon{Chr{_}, a}) : String}
      %drop_zero(a) : {Mp.unesc.go(s, SCon{Chr{10}, String.drop(a, 0n)}) == Mp.unesc.go(s, SCon{Chr{10}, _}) : String}
      {==}
    case False{} False{} False{}:
      %Equal.sym(String, Mp.unesc.fix(SCon{Chr{c}, a}), SCon{Chr{c}, a}, keep(SCon{Chr{c}, a}, h)) :
        {Mp.unesc.go(s, _) == Mp.unesc.go(s, SCon{Chr{c}, a}) : String}
      {==}

def go(s: String, +a: String, h: Unambiguous(s, a)) -> {Mp.unesc.go(Mp.esc(s), a) == String.reverse.go(s, a) : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      (here, tail) = h
      +x : String = SCon{Chr{c}, a}
      +step = folded(U32.is_eq(c, 34), U32.is_eq(c, 13), U32.is_eq(c, 10), c, Mp.esc(t), a, {==}, {==}, {==}, here)
      Equal.trans(String, Mp.unesc.go(Mp.esc(SCon{Chr{c}, t}), a), Mp.unesc.go(Mp.esc(t), x), String.reverse.go(t, x), step, go(t, x, tail))

def reverse_acc(s: String, +a: String, +b: String) -> {String.reverse.go(s, a ++ b) == String.reverse.go(s, a) ++ b : String}:
  match s:
    case SNil{}: {==}
    case SCon{c, t}: reverse_acc(t, SCon{c, a}, b)

def undo_reverse(s: String, +a: String) -> {String.reverse(String.reverse.go(s, a)) == String.reverse(a) ++ s : String}:
  match s:
    case SNil{}:
      Equal.sym(String, String.reverse(a) ++ SNil{}, String.reverse(a), Packed.append_nil(String.reverse(a)))
    case SCon{+c, +t}:
      +x : String = SCon{c, SNil{}}
      +next : String = SCon{c, a}
      +e = reverse_acc(a, SNil{}, x)
      Equal.trans(String, String.reverse(String.reverse.go(t, next)), String.reverse(next) ++ t, String.reverse(a) ++ SCon{c, t}, undo_reverse(t, next),
        (%Equal.sym(String, String.reverse(next), String.reverse(a) ++ x, e) : {_ ++ t == String.reverse(a) ++ SCon{c, t} : String};
          Packed.append_assoc(String.reverse(a), x, t)))

def unesc_esc(+s: String, h: Unambiguous(s, SNil{})) -> {Mp.unesc(Mp.esc(s)) == s : String}:
  %Equal.sym(String, Mp.unesc.go(Mp.esc(s), SNil{}), String.reverse(s), go(s, SNil{}, h)) : {String.reverse(_) == s : String}
  undo_reverse(s, SNil{})
