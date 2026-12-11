import Base
import ./pure.bend as S
import ./LAWS.bend as Laws

def prepend(h: Char, p: String & String) -> String & String:
  (l, r) = p
  (SCon{h, l}, r)

def break_line.if(newline: Bool, h: Char, t: String, next: Unit -> String & String) -> String & String:
  match newline:
    case True{}:
      (SNil{}, t)
    case False{}:
      prepend(h, next(Unit{}))

def break_line(s: String) -> String & String:
  match s:
    case SNil{}:
      (SNil{}, SNil{})
    case SCon{Chr{+c}, +t}:
      break_line.if(U32.is_eq(c, 10), Chr{c}, t, _ => break_line(t))

def line(+a: String, +b: String, valid: Laws.Line(a)) -> {break_line(a ++ SCon{'\n', b}) == (a, b) : String & String}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (not_lf, rest) = valid
      %Equal.sym(Bool, U32.is_eq(c, 10), False{}, not_lf) : {break_line.if(_, Chr{c}, t ++ SCon{'\n', b}, u => break_line(t ++ SCon{'\n', b})) == (SCon{Chr{c}, t}, b) : String & String}
      Equal.cong(String & String, String & String, p => prepend(Chr{c}, p), break_line(t ++ SCon{'\n', b}), (t, b), line(t, b, rest))

def recover.rest(d: String, p: String & String) -> String & (String & String):
  (s, h) = p
  (d, (s, h))

def recover.body(p: String & String) -> String & (String & String):
  (d, tail) = p
  recover.rest(d, break_line(tail))

def recover(s: String) -> String & (String & String):
  recover.body(break_line(String.drop(s, 17n)))

def body(+d: String, +s: String, +h: String, dl: Laws.Line(d), sl: Laws.Line(s)) ->
    {recover.body(break_line(d ++ SCon{'\n', s ++ SCon{'\n', h}})) == (d, (s, h)) : String & (String & String)}:
  %Equal.sym(String & String, break_line(d ++ SCon{'\n', s ++ SCon{'\n', h}}), (d, s ++ SCon{'\n', h}), line(d, s ++ SCon{'\n', h}, dl)) :
    {recover.body(_) == (d, (s, h)) : String & (String & String)}
  Equal.cong(String & String, String & (String & String), p => recover.rest(d, p), break_line(s ++ SCon{'\n', h}), (s, h), line(s, h, sl))

def drop_zero(+s: String) -> {String.drop(s, 0n) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def recover_exact(+d: String, +s: String, +h: String, dl: Laws.Line(d), sl: Laws.Line(s)) ->
    {recover(S.to_sign(d, s, h)) == (d, (s, h)) : String & (String & String)}:
  +raw : String = d ++ SCon{'\n', s ++ SCon{'\n', h}}
  Equal.trans(String & (String & String),
    recover.body(break_line(String.drop(raw, 0n))), recover.body(break_line(raw)), (d, (s, h)),
    Equal.cong(String, String & (String & String), x => recover.body(break_line(x)), String.drop(raw, 0n), raw, drop_zero(raw)),
    body(d, s, h, dl, sl))
