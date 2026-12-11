import Base
import ./template.bend as T

def no_close(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{c, t}:
      {String.starts_with(SCon{c, t ++ "}}"}, "}}") == False{} : Bool} & no_close(t)

type Head<-c: U32> is Data:
  Plain{brace: {U32.is_eq(c, 123) == False{} : Bool},
    set: {U32.is_eq(c, 61) == False{} : Bool}, section: {U32.is_eq(c, 35) == False{} : Bool},
    inverse: {U32.is_eq(c, 94) == False{} : Bool}, close: {U32.is_eq(c, 47) == False{} : Bool},
    comment: {U32.is_eq(c, 33) == False{} : Bool}, raw: {U32.is_eq(c, 38) == False{} : Bool},
    partial: {U32.is_eq(c, 62) == False{} : Bool}}

def ordinary(s: String) -> Type:
  match s:
    case SNil{}:
      Empty
    case SCon{Chr{c}, t}:
      Head<c>

def cut_suffix(+name: String, +acc: String, ok: no_close(name)) ->
    {T.cut.go(name ++ "}}", String.starts_with(name ++ "}}", "}}"), "}}", acc) ==
      (String.reverse(String.reverse.go(name, acc)), Some{""}) : String & Maybe<&2, String>}:
  match name:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      (no, nt) = ok
      %Equal.sym(Bool, String.starts_with(SCon{Chr{c}, t ++ "}}"}, "}}"), False{}, no) :
        {T.cut.go(SCon{Chr{c}, t ++ "}}"}, _, "}}", acc) == (String.reverse(String.reverse.go(t, SCon{Chr{c}, acc})), Some{""}) : String & Maybe<&2, String>}
      cut_suffix(t, SCon{Chr{c}, acc}, nt)

def rev_go(+s: String, +a: String, +b: String) ->
    {String.reverse.go(String.reverse.go(s, a), b) == String.reverse.go(a, s ++ b) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      rev_go(t, SCon{h, a}, b)

def append_nil(+s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      Equal.cong(String, String, x => SCon{h, x}, t ++ "", t, append_nil(t))

def close_exact(+name: String, ok: no_close(name)) ->
    {T.cut(name ++ "}}", "}}") == (name, Some{""}) : String & Maybe<&2, String>}:
  Equal.trans(String & Maybe<&2, String>, T.cut(name ++ "}}", "}}"), (String.reverse(String.reverse(name)), Some{""}), (name, Some{""}),
    cut_suffix(name, "", ok),
    Equal.cong(String, String & Maybe<&2, String>, s => (s, Some{""}), String.reverse(String.reverse(name)), name,
      Equal.trans(String, String.reverse(String.reverse(name)), name ++ "", name, rev_go(name, "", ""), append_nil(name))))

def sigil_plain(+c: U32, +t: String, h: Head<c>) -> {T.tag.sigil(c, t) == T.TVar{SCon{Chr{c}, t}} : T.Tok}:
  Plain{brace, set, sec, inv, close, comment, raw, part} = h
  +n = String.trim(t)
  +v : T.Tok = T.TVar{SCon{Chr{c}, t}}
  %Equal.sym(Bool, U32.is_eq(c, 61), False{}, set) : {T.tag.sigil.set(_, c, t) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 35), False{}, sec) : {Bool.pick(T.Tok, _, T.TOpen{n},
    Bool.pick(T.Tok, U32.is_eq(c, 94), T.TInv{n}, Bool.pick(T.Tok, U32.is_eq(c, 47), T.TClose{n},
      Bool.pick(T.Tok, U32.is_eq(c, 33), T.TSkip{}, Bool.pick(T.Tok, U32.is_eq(c, 38), T.TRaw{n}, Bool.pick(T.Tok, U32.is_eq(c, 62), T.TPart{n, ""}, v)))))) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 94), False{}, inv) : {Bool.pick(T.Tok, _, T.TInv{n}, Bool.pick(T.Tok, U32.is_eq(c, 47), T.TClose{n},
    Bool.pick(T.Tok, U32.is_eq(c, 33), T.TSkip{}, Bool.pick(T.Tok, U32.is_eq(c, 38), T.TRaw{n}, Bool.pick(T.Tok, U32.is_eq(c, 62), T.TPart{n, ""}, v))))) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 47), False{}, close) : {Bool.pick(T.Tok, _, T.TClose{n},
    Bool.pick(T.Tok, U32.is_eq(c, 33), T.TSkip{}, Bool.pick(T.Tok, U32.is_eq(c, 38), T.TRaw{n}, Bool.pick(T.Tok, U32.is_eq(c, 62), T.TPart{n, ""}, v)))) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 33), False{}, comment) : {Bool.pick(T.Tok, _, T.TSkip{},
    Bool.pick(T.Tok, U32.is_eq(c, 38), T.TRaw{n}, Bool.pick(T.Tok, U32.is_eq(c, 62), T.TPart{n, ""}, v))) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 38), False{}, raw) : {Bool.pick(T.Tok, _, T.TRaw{n}, Bool.pick(T.Tok, U32.is_eq(c, 62), T.TPart{n, ""}, v)) == v : T.Tok}
  %Equal.sym(Bool, U32.is_eq(c, 62), False{}, part) : {Bool.pick(T.Tok, _, T.TPart{n, ""}, v) == v : T.Tok}
  {==}

def brace_ok(+c: U32, h: Head<c>) -> {U32.is_eq(c, 123) == False{} : Bool}:
  Plain{b, set, sec, inv, close, comment, raw, part} = h
  b

def start_open(+c: U32, +t: String, no: {U32.is_eq(c, 123) == False{} : Bool}) ->
    {String.starts_with(SCon{Chr{c}, t}, "{") == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 123), False{}, no) : {String.starts_with.go.if("", t, _) == False{} : Bool}
  {==}

def lex_nonempty(+c: U32, +t: String, ok: no_close(SCon{Chr{c}, t}), +head: Head<c>,
    trim: {String.trim(SCon{Chr{c}, t}) == SCon{Chr{c}, t} : String}) ->
    {T.lex("{{", "}}", "{{" ++ (SCon{Chr{c}, t} ++ "}}")) == T.LTag{"", T.TVar{SCon{Chr{c}, t}}, ""} : T.Lex}:
  +n : String = SCon{Chr{c}, t}
  +src = n ++ "}}"
  %Equal.sym(Bool, String.starts_with(src, "{"), False{}, start_open(c, t ++ "}}", brace_ok(c, head))) :
    {T.lex.open(_, "", src, "}}") == T.LTag{"", T.TVar{n}, ""} : T.Lex}
  %Equal.sym(String & Maybe<&2, String>, T.cut(src, "}}"), (n, Some{""}), close_exact(n, ok)) :
    {T.lex.close("", False{}, _) == T.LTag{"", T.TVar{n}, ""} : T.Lex}
  %Equal.sym(String, String.trim(n), n, trim) : {T.LTag{"", T.tag.of(False{}, _), ""} == T.LTag{"", T.TVar{n}, ""} : T.Lex}
  Equal.cong(T.Tok, T.Lex, v => T.LTag{"", v, ""}, T.tag.sigil(c, t), T.TVar{n}, sigil_plain(c, t, head))

def lex_tag(+name: String, ok: no_close(name), head: ordinary(name), trim: {String.trim(name) == name : String}) ->
    {T.lex("{{", "}}", "{{" ++ (name ++ "}}")) == T.LTag{"", T.TVar{name}, ""} : T.Lex}:
  match name:
    case SNil{}:
      match head:
    case SCon{Chr{c}, t}:
      lex_nonempty(c, t, ok, head, trim)

def parse_tag(+name: String, ok: no_close(name), head: ordinary(name), trim: {String.trim(name) == name : String}) ->
    {T.parse("{{" ++ (name ++ "}}")) == Done{[T.NLine{}, T.NVar{T.path.of(name), False{}}]} : Result<&2, &2, String, List<&2, T.Node>>}:
  +src = "{{" ++ (name ++ "}}")
  %Equal.sym(T.Lex, T.lex("{{", "}}", src), T.LTag{"", T.TVar{name}, ""}, lex_tag(name, ok, head, trim)) :
    {T.parse.tree(T.toks.go(1n+String.length(src), _, Nil{}, T.TDelim{"{{", "}}"})) ==
      Done{[T.NLine{}, T.NVar{T.path.of(name), False{}}]} : Result<&2, &2, String, List<&2, T.Node>>}
  {==}
