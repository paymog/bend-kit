import Base

type Piece is Data:
  PieceText{c: Char}
  PieceHole{}

type Step is Data:
  PieceDone{}
  PieceEmit{piece: Piece, rest: String}

def code(c: Char) -> U32:
  match c:
    case Chr{x}: x

def left_pair(open: Bool, close: Bool, +h: Char, +t: String) -> Step:
  match open close:
    case True{} _: PieceEmit{PieceText{'{'}, t}
    case False{} True{}: PieceEmit{PieceHole{}, t}
    case False{} False{}: PieceEmit{PieceText{'{'}, SCon{h, t}}

def right_pair(close: Bool, +h: Char, +t: String) -> Step:
  match close:
    case True{}: PieceEmit{PieceText{'}'}, t}
    case False{}: PieceEmit{PieceText{'}'}, SCon{h, t}}

def after_left(t: String) -> Step:
  match t:
    case SNil{}: PieceEmit{PieceText{'{'}, SNil{}}
    case SCon{+h, +u}:
      +x = code(h)
      left_pair(U32.is_eq(x, 123), U32.is_eq(x, 125), h, u)

def after_right(t: String) -> Step:
  match t:
    case SNil{}: PieceEmit{PieceText{'}'}, SNil{}}
    case SCon{+h, u}: right_pair(U32.is_eq(code(h), 125), h, u)

def read_char(open: Bool, close: Bool, c: Char, t: String) -> Step:
  match open close:
    case True{} _: after_left(t)
    case False{} True{}: after_right(t)
    case False{} False{}: PieceEmit{PieceText{c}, t}

def read(s: String) -> Step:
  match s:
    case SNil{}: PieceDone{}
    case SCon{+h, t}:
      +x = code(h)
      read_char(U32.is_eq(x, 123), U32.is_eq(x, 125), h, t)

def scan(f: Nat, step: Step) -> List<&2, Piece>:
  match f step:
    case 0n _: Nil{}
    case 1n+_ PieceDone{}: Nil{}
    case 1n+g PieceEmit{p, t}: Con{p, scan(g, read(t))}

def pieces(+s: String) -> List<&2, Piece>:
  scan(String.length(s), read(s))

def splice(p: List<&2, Piece>, args: List<&2, String>) -> String:
  match p:
    case Nil{}: SNil{}
    case Con{PieceText{c}, t}: SCon{c, splice(t, args)}
    case Con{PieceHole{}, t}:
      match args:
        case Nil{}: String.append("{}", splice(t, Nil{}))
        case Con{a, more}: String.append(a, splice(t, more))

def Unbraced(+s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{+c, +t}:
      {U32.is_eq(code(c), 123) == False{} : Bool} &
      {U32.is_eq(code(c), 125) == False{} : Bool} &
      Unbraced(t)
