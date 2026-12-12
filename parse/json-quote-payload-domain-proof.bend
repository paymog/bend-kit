import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quote-payload-size-proof.bend as Size
import ./json-quote-scalar-proof.bend as Scalar
import ./json-quote-token-proof.bend as Token
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-partition-proof.bend as Partition
import ./json-string-spans-proof.bend as Span
import ./json-string-grammar-proof.bend as Text
import ./json-unicode-unit-proof.bend as U
import ../encoding/utf8-spec.bend as Utf8
import bend-mathlib@0.8.0.0/nat.bend as N

def first(+c: U32,+s: String,good: Utf8.scalars(SCon{Chr{c},s})) -> Utf8.scalar(c):
  (a,b) = good
  a

def scalar(p: Text.ScalarPiece,+s: String,raw: Utf8.scalars(Token.write(p,s)),good: Text.allowed(p,s)) ->
    Utf8.scalar(Size.value(Text.glyph(p))):
  match p:
    case Text.Direct{+c}: first(c,s,raw)
    case Text.ShortForm{+e}:
      (not_u,ok) = good
      Scalar.short_scalar(e,ok)
    case Text.HexScalar{+q}:
      (ds,hi,lo) = good
      Scalar.hex_scalar(q,ds,hi,lo)
    case Text.LoneLow{q}: ({==},{==})
    case Text.LoneHigh{q}: ({==},{==})
    case Text.SurrogatePair{+q,+r}:
      (a,b,hi,lo) = good
      Scalar.paired(U.value(q),U.value(r),hi,lo)

def prepend(g: Span.Glyph,+xs: List<&2,Span.Glyph>,head: Utf8.scalar(Size.value(g)),
    tail: Utf8.scalars(J.chars(Span.codes(xs)))) -> Utf8.scalars(J.chars(Span.codes(g <> xs))):
  match g:
    case Span.Glyph{c,w,v}: (head,tail)

def scalar_payload(ps: List<&2,Text.ScalarPiece>,+tail: String,raw: Utf8.scalars(Read.body(ps,tail)),
    good: Text.valid(ps,SCon{Chr{34},tail})) -> Utf8.scalars(Size.output(ps)):
  match ps:
    case Nil{}: Unit{}
    case Con{+p,+t}:
      (at,rest) = good
      +g = Text.glyph(p)
      +s = Read.body(t,tail)
      +checked : Utf8.scalars(Token.write(p,s)) =
        (%Equal.sym(String,Token.write(p,s),Read.body(p <> t,tail),Read.glyph_spelling(g,Text.glyphs(t),SCon{Chr{34},tail})) : Utf8.scalars(_); raw)
      prepend(g,Text.glyphs(t),scalar(p,s,checked,at),scalar_payload(t,tail,Partition.drop_glyph(g,s,checked),rest))

def document_size(+w: String,+s: String) -> N.le(Size.size(s),Size.size(w ++ SCon{Chr{34},s})):
  +q : String = SCon{Chr{34},s}
  +a = Size.size(s)
  +b = Size.size(q)
  +c = Size.size(w)
  +whole = Size.size(w ++ q)
  +next : N.le(a,b) = N.le_of_lt(a,1n+a,N.lt_succ_self(a))
  %Equal.sym(Nat,whole,Nat.add(c,b),Size.append_size(w,q)) : N.le(a,_)
  N.le_trans(a,b,Nat.add(c,b),next,N.le_add_left(b,c))

def domain(+w: String,+ps: List<&2,Text.ScalarPiece>,+tail: String,+lim: Nat,raw: Utf8.scalars(Read.body(ps,tail)),
    fit: N.lt(Nat.add(Size.size(w ++ SCon{Chr{34},Read.body(ps,tail)}),3n),lim),
    pair: Copy.Dup(Text.valid(ps,SCon{Chr{34},tail}))) -> Domain.Text(Size.output(ps),lim):
  (for_size,for_scalar) = pair
  +s = Read.body(ps,tail)
  +out = Size.size(Size.output(ps))
  +full = Size.size(w ++ SCon{Chr{34},s})
  +limit = N.le_trans(out,Size.size(s),full,Size.fits(ps,tail,for_size),document_size(w,s))
  (scalar_payload(ps,tail,raw,for_scalar),N.lt_of_le_of_lt(Nat.add(out,3n),Nat.add(full,3n),lim,N.add_le_add_right(out,full,3n,limit),fit))

def payload(+w: String,+ps: List<&2,Text.ScalarPiece>,+tail: String,+lim: Nat,raw: Utf8.scalars(Read.body(ps,tail)),
    input: N.lt(Nat.add(Size.size(w ++ SCon{Chr{34},Read.body(ps,tail)}),3n),lim),
    valid: Text.valid(ps,SCon{Chr{34},tail})) -> Domain.Text(Size.output(ps),lim):
  domain(w,ps,tail,lim,raw,input,Copy.valid(ps,SCon{Chr{34},tail},valid))
