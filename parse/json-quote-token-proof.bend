import Base
import ./json.bend as J
import ./json-unicode-unit-proof.bend as U
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span
import ./json-unicode-span-proof.bend as Unicode
import ./json-quote-lookahead-proof.bend as Look
import ../bytes/append-proof.bend as Word

def write_glyph(glyph: Span.Glyph,tail: String) -> String:
  Span.Glyph{c,w,v} = glyph
  SCon{Chr{c},w ++ tail}

def write(piece: G.ScalarPiece,tail: String) -> String:
  write_glyph(G.glyph(piece),tail)

def Write(piece: G.ScalarPiece,tail: String) -> String:
  match piece:
    case G.Direct{c}: SCon{Chr{c},tail}
    case G.ShortForm{e}: SCon{Chr{92},SCon{Chr{e},tail}}
    case G.HexScalar{q}: U.spell(q,tail)
    case G.LoneLow{q}: U.spell(q,tail)
    case G.LoneHigh{q}: U.spell(q,tail)
    case G.SurrogatePair{q,r}: U.spell(q,U.spell(r,tail))

def write_exact(piece: G.ScalarPiece,+tail: String) -> {Write(piece,tail) == write(piece,tail) : String}:
  match piece:
    case G.Direct{c}: {==}
    case G.ShortForm{c}: {==}
    case G.HexScalar{q}: {==}
    case G.LoneLow{q}: {==}
    case G.LoneHigh{q}: {==}
    case G.SurrogatePair{+q,+r}: Unicode.pair_spelling(q,r,tail)

type Reject<-s: String> is Type:
  MissingClose{end: {s == SNil{} : String}}
  BadRaw{c: U32,tail: String,form: {s == SCon{Chr{c},tail} : String},closed: {U32.is_eq(c,34) == False{} : Bool},
    slash: {U32.is_eq(c,92) == False{} : Bool},plain: {J.is_plain(c) == False{} : Bool}}
  MissingEscape{form: {s == "\\" : String}}
  BadShort{letter: U32,tail: String,form: {s == SCon{Chr{92},SCon{Chr{letter},tail}} : String},
    not_u: {U32.is_eq(letter,117) == False{} : Bool},bad: {J.is_simple(letter) == False{} : Bool}}
  BadUnit{body: String,form: {s == "\\u" ++ body : String},why: Look.BadHex<body>}
  BadFollower{q: U.Quad,body: String,form: {s == U.spell(q,"\\u" ++ body) : String},
    high: {J.is_hi(U.value(q)) == True{} : Bool},digits: U.digits(q),why: Look.BadHex<body>}

type Token<-s: String> is Type:
  TokenClose{rest: String,form: {s == SCon{Chr{34},rest} : String}}
  TokenGlyph{piece: G.ScalarPiece,rest: String,form: {s == Write(piece,rest) : String},allowed: G.allowed(piece,rest)}
  TokenReject{why: Reject<s>}

def high_next(+q: U.Quad,+s: String,hi: {J.is_hi(U.value(q)) == True{} : Bool},digits: U.digits(q),view: Look.HighAfter<s>) -> Token<U.spell(q,s)>:
  match view:
    case Look.Lone{proof}: TokenGlyph{G.LoneHigh{q},s,{==},(digits,hi,proof)}
    case Look.PairLow{+r,+tail,form,low_digits,lo}:
      +next = U.spell(r,tail)
      TokenGlyph{G.SurrogatePair{q,r},tail,Equal.cong(String,String,t => U.spell(q,t),s,next,form),(digits,low_digits,hi,lo)}
    case Look.MalformedNext{+body,form,why}:
      TokenReject{BadFollower{q,body,Equal.cong(String,String,t => U.spell(q,t),s,"\\u" ++ body,form),hi,digits,why}}

def classify_unit(high: Bool,low: Bool,+q: U.Quad,+tail: String,
    h: {J.is_hi(U.value(q)) == high : Bool},l: {J.is_lo(U.value(q)) == low : Bool},digits: U.digits(q)) -> Token<U.spell(q,tail)>:
  match high low:
    case False{} False{}: TokenGlyph{G.HexScalar{q},tail,{==},(digits,h,l)}
    case False{} True{}: TokenGlyph{G.LoneLow{q},tail,{==},(digits,h,l)}
    case True{} _: high_next(q,tail,h,digits,Look.after_high(tail))

def unit(+s: String,view: Look.HexPrefix<s>) -> Token<"\\u" ++ s>:
  match view:
    case Look.Short{size}: TokenReject{BadUnit{s,{==},Look.Incomplete{size}}}
    case Look.Bad{a,b,c,d,tail,form,bad}: TokenReject{BadUnit{s,{==},Look.NonHex{a,b,c,d,tail,form,bad}}}
    case Look.Unit4{+q,+tail,form,digits}:
      %Equal.sym(String,s,U.text(q) ++ tail,form) : Token<"\\u" ++ _>
      classify_unit(J.is_hi(U.value(q)),J.is_lo(U.value(q)),q,tail,{==},{==},digits)

def short_case(ok: Bool,+c: U32,+tail: String,not_u: {U32.is_eq(c,117) == False{} : Bool},valid: {J.is_simple(c) == ok : Bool}) ->
    Token<SCon{Chr{92},SCon{Chr{c},tail}}>:
  match ok:
    case True{}: TokenGlyph{G.ShortForm{c},tail,{==},(not_u,valid)}
    case False{}: TokenReject{BadShort{c,tail,{==},not_u,valid}}

def escape_case(is_u: Bool,+c: U32,+tail: String,test: {U32.is_eq(c,117) == is_u : Bool}) -> Token<SCon{Chr{92},SCon{Chr{c},tail}}>:
  match is_u:
    case False{}: short_case(J.is_simple(c),c,tail,test,{==})
    case True{}:
      %Equal.sym(U32,c,117,Word.u32_eq_true(c,117,test)) : Token<SCon{Chr{92},SCon{Chr{_},tail}}>
      unit(tail,Look.quad(tail))

def escaped(s: String) -> Token<SCon{Chr{92},s}>:
  match s:
    case SNil{}: TokenReject{MissingEscape{{==}}}
    case SCon{Chr{+c},+tail}: escape_case(U32.is_eq(c,117),c,tail,{==})

def dispatch(closed: Bool,slash: Bool,plain: Bool,+c: U32,+tail: String,
    qc: {U32.is_eq(c,34) == closed : Bool},bs: {U32.is_eq(c,92) == slash : Bool},raw: {J.is_plain(c) == plain : Bool}) -> Token<SCon{Chr{c},tail}>:
  match closed slash plain:
    case True{} _ _:
      TokenClose{tail,Equal.cong(U32,String,x => SCon{Chr{x},tail},c,34,Word.u32_eq_true(c,34,qc))}
    case False{} True{} _:
      %Equal.sym(U32,c,92,Word.u32_eq_true(c,92,bs)) : Token<SCon{Chr{_},tail}>
      escaped(tail)
    case False{} False{} True{}: TokenGlyph{G.Direct{c},tail,{==},raw}
    case False{} False{} False{}: TokenReject{BadRaw{c,tail,{==},qc,bs,raw}}

def split(s: String) -> Token<s>:
  match s:
    case SNil{}: TokenReject{MissingClose{{==}}}
    case SCon{Chr{+c},+t}: dispatch(U32.is_eq(c,34),U32.is_eq(c,92),J.is_plain(c),c,t,{==},{==},{==})
