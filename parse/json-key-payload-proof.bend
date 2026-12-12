import Base
import ./json.bend as J
import ./json-reference.bend as Project
import ./json-valid.bend as Domain
import ./json-quoted-agreement-proof.bend as Quote
import ./json-quoted-suffix-proof.bend as Suffix
import ./json-packed-escape-grammar-proof.bend as G
import ./json-packed-quoted-prefix-proof.bend as Packed
import ./json-quoted-prefix-proof.bend as Prefix
import ./json-string-grammar-proof.bend as Text
import ./json-quote-payload-size-proof.bend as Size
import ../encoding/encoding.bend as E
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text(v: J.Val) -> String:
  match v:
    case J.Str{s}: s
    case _: SNil{}

def inject(-b: Bytes.Bytes,+s: String,h: {Project.value(Ref.Str{b}) == J.Str{s} : J.Val}) -> {E.utf8.decode(b) == s : String}:
  Equal.cong(J.Val,String,text,Project.value(Ref.Str{b}),J.Str{s},h)

def actual(+xs: List<&2,G.EscapeRun>,+plain: List<&2,U32>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    ascii: Quote.RawAscii(xs,plain),dom: Domain.Text(Quote.text(xs,plain),lim)) ->
    {text(Project.value(Packed.value(xs,plain))) == Quote.text(xs,plain) : String}:
  Equal.cong(J.Val,String,text,Project.value(Packed.value(xs,plain)),J.Str{Quote.text(xs,plain)},Suffix.payload(xs,plain,lim,cap,ascii,dom))

def bound_at(+a: List<&2,Text.ScalarPiece>,+b: List<&2,Text.ScalarPiece>,+lim: Nat,
    same: {a == b : List<&2,Text.ScalarPiece>},dom: Domain.Text(Size.output(b),lim)) -> Domain.Text(Size.output(a),lim):
  %Equal.sym(List<&2,Text.ScalarPiece>,a,b,same) : Domain.Text(Size.output(_),lim)
  dom

def with_spelling(+xs: List<&2,G.EscapeRun>,+plain: List<&2,U32>,+ps: List<&2,Text.ScalarPiece>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    +same: {Quote.pieces(xs,plain) == ps : List<&2,Text.ScalarPiece>},ascii: Quote.RawAscii(xs,plain),
    dom: Domain.Text(Size.output(ps),lim)) ->
    {text(Project.value(Packed.value(xs,plain))) == Prefix.text(ps) : String}:
  +a = Quote.text(xs,plain)
  +b = Prefix.text(ps)
  Equal.trans(String,text(Project.value(Packed.value(xs,plain))),a,b,
    actual(xs,plain,lim,cap,ascii,bound_at(Quote.pieces(xs,plain),ps,lim,same,dom)),
    Equal.cong(List<&2,Text.ScalarPiece>,String,x => Prefix.text(x),Quote.pieces(xs,plain),ps,same))

def rename(-v: Ref.Val,+s: String,+t: String,h: {Project.value(v) == J.Str{s} : J.Val},same: {s == t : String}) ->
    {Project.value(v) == J.Str{t} : J.Val}:
  Equal.trans(J.Val,Project.value(v),J.Str{s},J.Str{t},h,Equal.cong(String,J.Val,x => J.Str{x},s,t,same))

def value(+xs: List<&2,G.EscapeRun>,+plain: List<&2,U32>,+ps: List<&2,Text.ScalarPiece>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    +same: {Quote.pieces(xs,plain) == ps : List<&2,Text.ScalarPiece>},ascii: Quote.RawAscii(xs,plain),
    dom: Domain.Text(Size.output(ps),lim)) ->
    {Project.value(Packed.value(xs,plain)) == J.Str{Prefix.text(ps)} : J.Val}:
  rename(Packed.value(xs,plain),Quote.text(xs,plain),Prefix.text(ps),
    Suffix.payload(xs,plain,lim,cap,ascii,bound_at(Quote.pieces(xs,plain),ps,lim,same,dom)),
    Equal.cong(List<&2,Text.ScalarPiece>,String,x => Prefix.text(x),Quote.pieces(xs,plain),ps,same))
