import Base
import ./json.bend as J
import ./json-quote-token-proof.bend as Token
import ./json-quote-packed-lookahead-proof.bend as Look
import ./json-quoted-agreement-proof.bend as Quote
import ./json-unicode-unit-proof.bend as U
import ./json-string-grammar-proof.bend as Text
import ./json-packed-escape-grammar-proof.bend as Packed
import ./json-packed-short-proof.bend as Short
import ./json-string-spans-proof.bend as Span
import ../encoding/utf8-spec.bend as Utf8

def body_head(+s: String,g: Span.Glyph) -> Look.WireHead<Token.write_glyph(g,s)>:
  match g:
    case Span.Glyph{c,w,v}: Look.WireHead{c,w ++ s,{==}}

def high_after(+s: String,shape: Look.WireHead<s>,valid: Utf8.scalars(s),good: Text.NotLow<s>) -> Packed.NotLow<Look.bytes(s)>:
  Look.WireHead{+c,+tail,+form} = shape
  %Equal.sym(String,s,SCon{Chr{c},tail},form) : Packed.NotLow<Look.bytes(_)>
  Look.translate(c,tail,(%form : Utf8.scalars(_); valid),(%form : Text.NotLow<_>; good))

def ascii_join(a: String,+b: String,h: Quote.Ascii(a),good: Quote.Ascii(b)) -> Quote.Ascii(a ++ b):
  match a:
    case SNil{}: good
    case SCon{Chr{c},tail}:
      (head,rest) = h
      (head,ascii_join(tail,b,rest,good))

def literal_ascii(x: Short.Short) -> {U32.is_lt(Short.letter(x),128) == True{} : Bool}:
  match x:
    case Short.Quote{}: {==}
    case Short.Slash{}: {==}
    case Short.ReverseSlash{}: {==}
    case Short.Backspace{}: {==}
    case Short.FormFeed{}: {==}
    case Short.LineFeed{}: {==}
    case Short.CarriageReturn{}: {==}
    case Short.Tab{}: {==}

def short_ascii(+e: U32,w: Sigma<&2,&2,Short.Short,x => {e == Short.letter(x) : U32}>) -> {U32.is_lt(e,128) == True{} : Bool}:
  (+x,eq) = w
  %Equal.sym(U32,e,Short.letter(x),eq) : {U32.is_lt(_,128) == True{} : Bool}
  literal_ascii(x)

def UnitParts(+q: U.Quad) -> Type:
  Quote.Ascii(Look.unit_source(q)) & U.digits(q)

def unit_parts(+a: U32,+b: U32,+c: U32,+d: U32,+ha: {J.is_hex(a) == True{} : Bool},+hb: {J.is_hex(b) == True{} : Bool},
    +hc: {J.is_hex(c) == True{} : Bool},+hd: {J.is_hex(d) == True{} : Bool}) -> UnitParts(U.Quad{a,b,c,d}):
  (Look.unit_ascii(U.Quad{a,b,c,d},(ha,hb,hc,hd)),(ha,hb,hc,hd))

def unit(q: U.Quad,ds: U.digits(q)) -> UnitParts(q):
  U.Quad{+a,+b,+c,+d} = q
  (ha,hb,hc,hd) = ds
  unit_parts(a,b,c,d,ha,hb,hc,hd)

def Special(+p: Text.ScalarPiece,+s: String) -> Type:
  Quote.Part(p) & Packed.allowed(p,Look.bytes(s))

def scalar_unit(low: Bool,+q: U.Quad,+s: String,hi: {J.is_hi(U.value(q)) == False{} : Bool},lo: {J.is_lo(U.value(q)) == low : Bool},
    bits: UnitParts(q)) -> Special(Bool.pick(Text.ScalarPiece,low,Text.LoneLow{q},Text.HexScalar{q}),s):
  match low:
    case False{}:
      (ascii,digits) = bits
      (ascii,(digits,hi,lo))
    case True{}:
      (ascii,digits) = bits
      (ascii,(digits,hi,lo))

def high_unit(+q: U.Quad,+s: String,hi: {J.is_hi(U.value(q)) == True{} : Bool},bits: UnitParts(q),
    next: Packed.NotLow<Look.bytes(s)>) -> Special(Text.LoneHigh{q},s):
  (ascii,digits) = bits
  (ascii,(digits,hi,next))

def pair_unit(+q: U.Quad,+r: U.Quad,+s: String,hi: {J.is_hi(U.value(q)) == True{} : Bool},lo: {J.is_lo(U.value(r)) == True{} : Bool},
    left: UnitParts(q),right: UnitParts(r)) -> Special(Text.SurrogatePair{q,r},s):
  (a,qa) = left
  (b,rb) = right
  (ascii_join(Look.unit_source(q),Look.unit_source(r),a,b),(qa,rb,hi,lo))

def short_cert(+e: U32,+s: String,+ok: {J.is_simple(e) == True{} : Bool}) -> Special(Text.ShortForm{e},s):
  (({==},(short_ascii(e,Short.classify(e,ok)),Unit{})),ok)

def DirectType(+p: Text.ScalarPiece) -> Data:
  match p:
    case Text.Direct{c}: {U32.is_lt(c,128) == False{} : Bool}
    case _: Unit

def special(p: Text.ScalarPiece,+s: String,+side: DirectType(p),scalar: Utf8.scalars(Token.write(p,s)),
    after: Utf8.scalars(s),nz: Look.WireHead<s>,good: Text.allowed(p,s)) -> Special(p,s):
  match p:
    case Text.Direct{+c}:
      (head,rest) = scalar
      (side,(side,head))
    case Text.ShortForm{+e}:
      (not_u,ok) = good
      short_cert(e,s,ok)
    case Text.HexScalar{+q}:
      (ds,hi,lo) = good
      scalar_unit(False{},q,s,hi,lo,unit(q,ds))
    case Text.LoneLow{+q}:
      (ds,hi,lo) = good
      scalar_unit(True{},q,s,hi,lo,unit(q,ds))
    case Text.LoneHigh{+q}:
      (ds,hi,not_low) = good
      high_unit(q,s,hi,unit(q,ds),high_after(s,nz,after,not_low))
    case Text.SurrogatePair{+q,+r}:
      (a,b,hi,lo) = good
      pair_unit(q,r,s,hi,lo,unit(q,a),unit(r,b))
