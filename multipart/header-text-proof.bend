import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import ./multipart.bend as Mp
import ./escape-proof.bend as Escape

def NoByte(s: String, +x: U32) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{Chr{+c}, tail}: {U32.is_eq(c, x) == False{} : Bool} & NoByte(tail, x)

def no_byte_append(a: String, +b: String, +x: U32, ah: NoByte(a, x), bh: NoByte(b, x)) -> NoByte(a ++ b, x):
  match a:
    case SNil{}: bh
    case SCon{Chr{c}, tail}:
      (ok, rest) = ah
      (ok, no_byte_append(tail, b, x, rest, bh))

def escape_lf(q: Bool, r: Bool, l: Bool, +c: U32, h: {U32.is_eq(c, 10) == l : Bool}) ->
    NoByte(Bool.pick(String, q, "%22", Bool.pick(String, r, "%0D", Bool.pick(String, l, "%0A", SCon{Chr{c}, SNil{}}))), 10):
  match q r l:
    case True{} _ _: ({==}, ({==}, ({==}, Unit{})))
    case False{} True{} _: ({==}, ({==}, ({==}, Unit{})))
    case False{} False{} True{}: ({==}, ({==}, ({==}, Unit{})))
    case False{} False{} False{}: (h, Unit{})

def escaped_line(s: String) -> NoByte(Mp.esc(s), 10):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}:
      no_byte_append(Mp.esc.one(c), Mp.esc(t), 10, escape_lf(U32.is_eq(c, 34), U32.is_eq(c, 13), U32.is_eq(c, 10), c, {==}), escaped_line(t))

def split_first(s: String, +suffix: String, +sep: U32, h: NoByte(s, sep)) ->
    {String.split(s ++ SCon{Chr{sep}, suffix}, Chr{sep}) == Con{s, String.split(suffix, Chr{sep})} : List<&2, String>}:
  match s:
    case SNil{}:
      +eq = Equal.trans(Bool, U32.is_eq(sep, sep), Nat.is_eq(U32.to_nat(sep), U32.to_nat(sep)), True{}, L.u32_is_eq_nat(sep, sep), N.is_eq_refl(U32.to_nat(sep)))
      %Equal.sym(Bool, Char.is_eq(Chr{sep}, Chr{sep}), True{}, eq) :
        {String.split.fin(Chr{sep}, String.split(suffix, Chr{sep}), _) == Con{SNil{}, String.split(suffix, Chr{sep})} : List<&2, String>}
      {==}
    case SCon{Chr{+c}, +t}:
      (ok, rest) = h
      %Equal.sym(Bool, U32.is_eq(c, sep), False{}, ok) :
        {String.split.fin(Chr{c}, String.split(t ++ SCon{Chr{sep}, suffix}, Chr{sep}), _) == Con{SCon{Chr{c}, t}, String.split(suffix, Chr{sep})} : List<&2, String>}
      %Equal.sym(List<&2, String>, String.split(t ++ SCon{Chr{sep}, suffix}, Chr{sep}), Con{t, String.split(suffix, Chr{sep})}, split_first(t, suffix, sep, rest)) :
        {String.split.push(Chr{c}, _) == Con{SCon{Chr{c}, t}, String.split(suffix, Chr{sep})} : List<&2, String>}
      {==}

def unsplit(s: String, +sep: U32, h: NoByte(s, sep)) -> {String.split(s, Chr{sep}) == Con{s, Nil{}} : List<&2, String>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}:
      (ok, rest) = h
      %Equal.sym(Bool, U32.is_eq(c, sep), False{}, ok) :
        {String.split.fin(Chr{c}, String.split(t, Chr{sep}), _) == Con{SCon{Chr{c}, t}, Nil{}} : List<&2, String>}
      %Equal.sym(List<&2, String>, String.split(t, Chr{sep}), Con{t, Nil{}}, unsplit(t, sep, rest)) :
        {String.split.push(Chr{c}, _) == Con{SCon{Chr{c}, t}, Nil{}} : List<&2, String>}
      {==}

def reverse_append(s: String, +t: String, +acc: String) ->
    {String.reverse.go(s ++ t, acc) == String.reverse.go(t, String.reverse.go(s, acc)) : String}:
  match s:
    case SNil{}: {==}
    case SCon{c, tail}: reverse_append(tail, t, SCon{c, acc})

def snoc(+s: String, +h: Char) -> String:
  s ++ SCon{h, SNil{}}

def reverse_snoc(s: String, +acc: String, +h: Char) -> {String.reverse.go(s, snoc(acc, h)) == snoc(String.reverse.go(s, acc), h) : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c, t}: reverse_snoc(t, SCon{c, acc}, h)

def kept(s: String, +x: Char, +acc: String, +h: Char, +space: Bool) ->
    {Mp.trim_end.cons(h, String.reverse.go(s, SCon{x, acc}), space) == SCon{h, String.reverse.go(s, SCon{x, acc})} : String}:
  match s:
    case SNil{}: {==}
    case SCon{+c, t}: kept(t, c, SCon{x, acc}, h, space)

def trim_start_nil(space: Bool, +h: Char) ->
    {String.reverse(String.trim_start.if(SNil{}, h, space)) == Mp.trim_end.cons(h, SNil{}, space) : String}:
  match space:
    case True{}: {==}
    case False{}: {==}

def trim_start_more(space: Bool, +x: Char, +q: String, +h: Char,
    rec: {String.reverse(String.trim_start(snoc(q, h))) == Mp.trim_end.cons(h, String.reverse(String.trim_start(q)), Char.is_space(h)) : String}) ->
    {String.reverse(String.trim_start.if(snoc(q, h), x, space)) == Mp.trim_end.cons(h, String.reverse(String.trim_start.if(q, x, space)), Char.is_space(h)) : String}:
  match space:
    case True{}: rec
    case False{}:
      %Equal.sym(String, Mp.trim_end.cons(h, String.reverse.go(q, SCon{x, SNil{}}), Char.is_space(h)), SCon{h, String.reverse.go(q, SCon{x, SNil{}})}, kept(q, x, SNil{}, h, Char.is_space(h))) :
        {String.reverse.go(snoc(q, h), SCon{x, SNil{}}) == _ : String}
      reverse_append(q, SCon{h, SNil{}}, SCon{x, SNil{}})

def trim_start_snoc(r: String, +h: Char) ->
    {String.reverse(String.trim_start(snoc(r, h))) == Mp.trim_end.cons(h, String.reverse(String.trim_start(r)), Char.is_space(h)) : String}:
  match r:
    case SNil{}: trim_start_nil(Char.is_space(h), h)
    case SCon{+x, +q}: trim_start_more(Char.is_space(x), x, q, h, trim_start_snoc(q, h))

def trim_end_same(s: String) -> {Mp.trim_end(s) == String.trim_end(s) : String}:
  match s:
    case SNil{}: {==}
    case SCon{+h, +t}:
      %Equal.sym(String, String.reverse.go(t, SCon{h, SNil{}}), snoc(String.reverse(t), h), reverse_snoc(t, SNil{}, h)) :
        {Mp.trim_end.cons(h, Mp.trim_end(t), Char.is_space(h)) == String.reverse(String.trim_start(_)) : String}
      %Equal.sym(String, Mp.trim_end(t), String.trim_end(t), trim_end_same(t)) :
        {Mp.trim_end.cons(h, _, Char.is_space(h)) == String.reverse(String.trim_start(snoc(String.reverse(t), h))) : String}
      Equal.sym(String, String.reverse(String.trim_start(snoc(String.reverse(t), h))), Mp.trim_end.cons(h, String.trim_end(t), Char.is_space(h)), trim_start_snoc(String.reverse(t), h))

def trim_end_byte(+s: String, +c: U32, h: {Char.is_space(Chr{c}) == False{} : Bool}) ->
    {String.trim_end(s ++ SCon{Chr{c}, SNil{}}) == s ++ SCon{Chr{c}, SNil{}} : String}:
  +t : String = SCon{Chr{c}, SNil{}}
  +x = s ++ t
  %Equal.sym(String, String.reverse(x), String.reverse.go(t, String.reverse(s)), reverse_append(s, t, SNil{})) :
    {String.reverse(String.trim_start(_)) == x : String}
  %Equal.sym(Bool, Char.is_space(Chr{c}), False{}, h) :
    {String.reverse(String.trim_start.if(String.reverse(s), Chr{c}, _)) == x : String}
  %reverse_append(s, t, SNil{}) : {String.reverse(_) == x : String}
  Escape.undo_reverse(x, SNil{})

def trim_end_cr(+s: String) -> {String.trim_end(s ++ "\r") == String.trim_end(s) : String}:
  %Equal.sym(String, String.reverse(s ++ "\r"), String.reverse.go("\r", String.reverse(s)), reverse_append(s, "\r", SNil{})) :
    {String.reverse(String.trim_start(_)) == String.trim_end(s) : String}
  {==}

def no_byte(+s: String, +x: U32) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{+c}, t}:
      Bool.and(Bool.not(U32.is_eq(c, x)), no_byte(t, x))

def literal(ok: Bool, +c: U32, +t: String, +x: U32, e: {U32.is_eq(c, x) == ok : Bool}, h: {Bool.and(Bool.not(ok), no_byte(t, x)) == True{} : Bool},
    rec: {no_byte(t, x) == True{} : Bool} -> NoByte(t, x)) -> NoByte(SCon{Chr{c}, t}, x):
  match ok:
    case False{}: (e, rec(h))
    case True{}:
      Empty.absurd(NoByte(SCon{Chr{c}, t}, x), BoolProof.false_ne_true()(h))

def no_byte_lit(s: String, +x: U32, h: {no_byte(s, x) == True{} : Bool}) -> NoByte(s, x):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +t}:
      literal(U32.is_eq(c, x), c, t, x, {==}, h, next => no_byte_lit(t, x, next))
