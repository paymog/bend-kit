import Base
import ./fmt.bend as F
import ./format-model.bend as M

def token(p: M.Piece) -> F.Tok:
  match p:
    case M.PieceText{c}: F.TChr{c}
    case M.PieceHole{}: F.THole{}

def native(s: M.Step) -> F.Tok & String:
  match s:
    case M.PieceDone{}: (F.TEnd{}, SNil{})
    case M.PieceEmit{p, t}: (token(p), t)

def left_pair(open: Bool, close: Bool, +h: Char, +t: String) ->
    {F.Fmt.next.open.if(open, close, h, t) == native(M.left_pair(open, close, h, t)) : F.Tok & String}:
  match open close:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def right_pair(close: Bool, +h: Char, +t: String) ->
    {F.Fmt.next.close.if(close, h, t) == native(M.right_pair(close, h, t)) : F.Tok & String}:
  match close:
    case True{}: {==}
    case False{}: {==}

def left(+t: String) -> {F.Fmt.next.open(t) == native(M.after_left(t)) : F.Tok & String}:
  match t:
    case SNil{}: {==}
    case SCon{Chr{+h}, +u}: left_pair(U32.is_eq(h, 123), U32.is_eq(h, 125), Chr{h}, u)

def right(+t: String) -> {F.Fmt.next.close(t) == native(M.after_right(t)) : F.Tok & String}:
  match t:
    case SNil{}: {==}
    case SCon{Chr{+h}, +u}: right_pair(U32.is_eq(h, 125), Chr{h}, u)

def read_char(open: Bool, close: Bool, +c: Char, +t: String) ->
    {F.Fmt.next.pick(open, close, c, t) == native(M.read_char(open, close, c, t)) : F.Tok & String}:
  match open close:
    case True{} _: left(t)
    case False{} True{}: right(t)
    case False{} False{}: {==}

def read(+tpl: String) -> {F.Fmt.next(tpl) == native(M.read(tpl)) : F.Tok & String}:
  match tpl:
    case SNil{}: {==}
    case SCon{Chr{+c}, +t}: read_char(U32.is_eq(c, 123), U32.is_eq(c, 125), Chr{c}, t)

def scan(f: Nat, +step: M.Step, +args: List<&2, String>) ->
    {F.Fmt.format.go(f, native(step), args) == M.splice(M.scan(f, step), args) : String}:
  match f step:
    case 0n _: {==}
    case 1n+g M.PieceDone{}: {==}
    case 1n+ +g M.PieceEmit{M.PieceText{+c}, +t}:
      %Equal.sym(F.Tok & String, F.Fmt.next(t), native(M.read(t)), read(t)) :
        {SCon{c, F.Fmt.format.go(g, _, args)} == SCon{c, M.splice(M.scan(g, M.read(t)), args)} : String}
      Equal.cong(String, String, u => SCon{c, u}, F.Fmt.format.go(g, native(M.read(t)), args),
        M.splice(M.scan(g, M.read(t)), args), scan(g, M.read(t), args))
    case 1n+ +g M.PieceEmit{M.PieceHole{}, +t}:
      match args:
        case Nil{}:
          %Equal.sym(F.Tok & String, F.Fmt.next(t), native(M.read(t)), read(t)) :
            {String.append("{}", F.Fmt.format.go(g, _, Nil{})) == String.append("{}", M.splice(M.scan(g, M.read(t)), Nil{})) : String}
          Equal.cong(String, String, x => String.append("{}", x), F.Fmt.format.go(g, native(M.read(t)), Nil{}),
            M.splice(M.scan(g, M.read(t)), Nil{}), scan(g, M.read(t), Nil{}))
        case Con{+a, +more}:
          %Equal.sym(F.Tok & String, F.Fmt.next(t), native(M.read(t)), read(t)) :
            {String.append(a, F.Fmt.format.go(g, _, more)) == String.append(a, M.splice(M.scan(g, M.read(t)), more)) : String}
          Equal.cong(String, String, x => String.append(a, x), F.Fmt.format.go(g, native(M.read(t)), more),
            M.splice(M.scan(g, M.read(t)), more), scan(g, M.read(t), more))

def splice(+tpl: String, +args: List<&2, String>) ->
    {F.Fmt.format(tpl, args) == M.splice(M.pieces(tpl), args) : String}:
  +f = String.length(tpl)
  %Equal.sym(F.Tok & String, F.Fmt.next(tpl), native(M.read(tpl)), read(tpl)) :
    {F.Fmt.format.go(f, _, args) == M.splice(M.pieces(tpl), args) : String}
  scan(f, M.read(tpl), args)

def plain_head(+x: U32, +t: String, +args: List<&2, String>, open: {U32.is_eq(x, 123) == False{} : Bool},
    close: {U32.is_eq(x, 125) == False{} : Bool}, rest: {F.Fmt.format(t, args) == t : String}) ->
    {F.Fmt.format(SCon{Chr{x}, t}, args) == SCon{Chr{x}, t} : String}:
  %Equal.sym(Bool, U32.is_eq(x, 123), False{}, open) :
    {F.Fmt.format.go(1n+String.length(t), F.Fmt.next.pick(_, U32.is_eq(x, 125), Chr{x}, t), args) == SCon{Chr{x}, t} : String}
  %Equal.sym(Bool, U32.is_eq(x, 125), False{}, close) :
    {F.Fmt.format.go(1n+String.length(t), F.Fmt.next.pick(False{}, _, Chr{x}, t), args) == SCon{Chr{x}, t} : String}
  Equal.cong(String, String, u => SCon{Chr{x}, u}, F.Fmt.format(t, args), t, rest)

def plain(+tpl: String, +args: List<&2, String>, h: M.Unbraced(tpl)) ->
    {F.Fmt.format(tpl, args) == tpl : String}:
  match tpl:
    case SNil{}: {==}
    case SCon{Chr{+x}, +t}:
      (open, close, rest) = h
      plain_head(x, t, args, open, close, plain(t, args, rest))
