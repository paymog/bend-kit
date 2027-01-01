import Base
import ./json.bend as J
import ./json-string-grammar-proof.bend as Text
import ./json-string-spans-proof.bend as Span
import ./json-quote-recognize-proof.bend as Read
import ./json-quoted-agreement-proof.bend as Quote
import ./json-unicode-unit-proof.bend as U
import ./json-unicode-span-proof.bend as Unicode
import ./json-packed-short-proof.bend as Short
import ./json-packed-raw-proof.bend as Raw
import ./json-root-proof.bend as Root
import ../encoding/utf8-spec.bend as Utf8
import ../regex/utf8-input-proof.bend as Input
import ../bytes/append-proof.bend as Word
import bend-mathlib@0.8.0.0/nat.bend as N

def point(+c: U32) -> String:
  SCon{Chr{c},SNil{}}

def size(+s: String) -> Nat:
  String.length(Utf8.encode(s))

def value(g: Span.Glyph) -> U32:
  Span.Glyph{c,w,v} = g
  v

def output(+ps: List<&2,Text.ScalarPiece>) -> String:
  J.chars(Span.codes(Text.glyphs(ps)))

def max_three(small: Bool,+c: U32) -> N.le(String.length(Utf8.point.three(small,c,SNil{})),4n):
  match small:
    case True{}: {==}
    case False{}: {==}

def max_two(small: Bool,+c: U32) -> N.le(String.length(Utf8.point.two(small,c,SNil{})),4n):
  match small:
    case True{}: {==}
    case False{}: max_three(U32.is_lt(c,65536),c)

def max_one(small: Bool,+c: U32) -> N.le(String.length(Utf8.point(small,c,SNil{})),4n):
  match small:
    case True{}: {==}
    case False{}: max_two(U32.is_lt(c,2048),c)

def at_most_four(+c: U32) -> N.le(size(point(c)),4n):
  max_one(U32.is_lt(c,128),c)

def ascii_out(tag: Short.Short) -> {size(point(J.esc.simple(Short.letter(tag)))) == 1n : Nat}:
  match tag:
    case Short.Quote{}: {==}
    case Short.Slash{}: {==}
    case Short.ReverseSlash{}: {==}
    case Short.Backspace{}: {==}
    case Short.FormFeed{}: {==}
    case Short.LineFeed{}: {==}
    case Short.CarriageReturn{}: {==}
    case Short.Tab{}: {==}

def short_out(+e: U32,tag: Sigma<&2,&2,Short.Short,t => {e == Short.letter(t) : U32}>) -> {size(point(J.esc.simple(e))) == 1n : Nat}:
  (+t,same) = tag
  %Equal.sym(U32,e,Short.letter(t),same) : {size(point(J.esc.simple(_))) == 1n : Nat}
  ascii_out(t)

def bounded(+c: U32,+raw: String,four: N.le(4n,String.length(raw))) -> N.le(size(point(c)),size(raw)):
  N.le_trans(size(point(c)),4n,size(raw),at_most_four(c),N.le_trans(4n,String.length(raw),size(raw),four,Root.char_bound(raw)))

def unit_length(q: U.Quad) -> {String.length(Unicode.escape_text(q)) == 6n : Nat}:
  match q:
    case U.Quad{a,b,c,d}: {==}

def unit_room(+q: U.Quad) -> N.le(4n,String.length(Unicode.escape_text(q))):
  %Equal.sym(Nat,String.length(Unicode.escape_text(q)),6n,unit_length(q)) : N.le(4n,_)
  {==}

def pair_room(+q: U.Quad,+r: U.Quad) -> N.le(4n,String.length(Raw.source(Text.glyph(Text.SurrogatePair{q,r})))):
  +a = Unicode.escape_text(q)
  +b = Unicode.escape_text(r)
  +x = String.length(a)
  %Equal.sym(Nat,String.length(a ++ b),Nat.add(x,String.length(b)),Word.length_append(a,b)) : N.le(4n,_)
  N.le_trans(4n,x,Nat.add(x,String.length(b)),unit_room(q),N.le_add_right(x,String.length(b)))

def fits_piece(p: Text.ScalarPiece,+tail: String,good: Text.allowed(p,tail)) ->
    N.le(size(point(value(Text.glyph(p)))),size(Raw.source(Text.glyph(p)))):
  match p:
    case Text.Direct{c}: N.le_refl(size(point(c)))
    case Text.ShortForm{+e}:
      (not_u,ok) = good
      +raw = Raw.source(Text.glyph(Text.ShortForm{e}))
      %Equal.sym(Nat,size(point(J.esc.simple(e))),1n,short_out(e,Short.classify(e,ok))) : N.le(_,size(raw))
      N.le_trans(1n,2n,size(raw),{==},Root.char_bound(raw))
    case Text.HexScalar{+q}: bounded(U.value(q),Unicode.escape_text(q),unit_room(q))
    case Text.LoneLow{+q}: bounded(65533,Unicode.escape_text(q),unit_room(q))
    case Text.LoneHigh{+q}: bounded(65533,Unicode.escape_text(q),unit_room(q))
    case Text.SurrogatePair{+q,+r}: bounded(J.join((U.value(q),U.value(r))),Raw.source(Text.glyph(Text.SurrogatePair{q,r})),pair_room(q,r))

def append_size(+a: String,+b: String) -> {size(a ++ b) == Nat.add(size(a),size(b)) : Nat}:
  +x = Utf8.encode(a)
  +y = Utf8.encode(b)
  %Equal.sym(String,Utf8.encode(a ++ b),x ++ y,Input.encode.append(a,b)) : {String.length(_) == Nat.add(size(a),size(b)) : Nat}
  Word.length_append(x,y)

def output_head(g: Span.Glyph,+xs: List<&2,Span.Glyph>) ->
    {J.chars(Span.codes(g <> xs)) == point(value(g)) ++ J.chars(Span.codes(xs)) : String}:
  match g:
    case Span.Glyph{c,w,v}: {==}

def join(+p: Text.ScalarPiece,+ps: List<&2,Text.ScalarPiece>,+tail: String,
    head: N.le(size(point(value(Text.glyph(p)))),size(Raw.source(Text.glyph(p)))),rest: N.le(size(output(ps)),size(Read.body(ps,tail)))) ->
    N.le(size(output(p <> ps)),size(Read.body(p <> ps,tail))):
  +g = Text.glyph(p)
  +gs = Text.glyphs(ps)
  +a = point(value(g))
  +b = output(ps)
  +c = Raw.source(g)
  +d = Read.body(ps,tail)
  %Equal.sym(String,output(p <> ps),a ++ b,output_head(g,gs)) : N.le(size(_),size(Read.body(p <> ps,tail)))
  %Equal.sym(String,Read.body(p <> ps,tail),c ++ d,Quote.spell_cons(g,gs,SCon{Chr{34},tail})) : N.le(size(a ++ b),size(_))
  %Equal.sym(Nat,size(a ++ b),Nat.add(size(a),size(b)),append_size(a,b)) : N.le(_,size(c ++ d))
  %Equal.sym(Nat,size(c ++ d),Nat.add(size(c),size(d)),append_size(c,d)) : N.le(Nat.add(size(a),size(b)),_)
  N.add_le_add(size(a),size(b),size(c),size(d),head,rest)

def fits(ps: List<&2,Text.ScalarPiece>,+tail: String,grammar: Text.valid(ps,SCon{Chr{34},tail})) -> N.le(size(output(ps)),size(Read.body(ps,tail))):
  match ps:
    case Nil{}: N.zero_le(size(Read.body(Nil{},tail)))
    case Con{+p,+t}:
      (first,rest) = grammar
      join(p,t,tail,fits_piece(p,Read.body(t,tail),first),fits(t,tail,rest))
