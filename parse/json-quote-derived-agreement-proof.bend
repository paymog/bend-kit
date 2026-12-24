import Base
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-partition-proof.bend as Packed
import ./json-quote-packed-lookahead-proof.bend as Look
import ./json-quote-payload-size-proof.bend as Size
import ./json-quote-payload-domain-proof.bend as Payload
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quoted-agreement-proof.bend as Quote
import ./json-quoted-prefix-proof.bend as Prefix
import ./json-quoted-suffix-proof.bend as Suffix
import ./json-string-grammar-proof.bend as G
import ./json-string-spans-proof.bend as Span
import ./json-packed-escape-grammar-proof.bend as Grammar
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Agreement(+s: String) -> Type:
  {Project.result(Ref.parse.bytes(Ref.utf8(s))) == J.parse(s) : Maybe<&2,J.Val>}

def packed_result(+s: String) -> Maybe<&2,J.Val>:
  Project.result(Ref.parse.bytes(Ref.utf8(s)))

# Keep the source abstract while transporting parser results (bendlang/bend#1071).
def transport(+s: String,+t: String,+eq: {s == t : String},given: Agreement(t)) -> Agreement(s):
  +a = packed_result(s)
  +b = packed_result(t)
  +c = J.parse(t)
  +d = J.parse(s)
  Equal.trans(Maybe<&2,J.Val>,a,b,d,Equal.cong(String,Maybe<&2,J.Val>,x => packed_result(x),s,t,eq),
    Equal.trans(Maybe<&2,J.Val>,b,c,d,given,Equal.cong(String,Maybe<&2,J.Val>,x => J.parse(x),t,s,Equal.sym(String,s,t,eq))))

def input_at(+s: String,+t: String,+lim: Nat,e: {s == t : String},given: Domain.Text(s,lim)) -> Domain.Text(t,lim):
  %e : Domain.Text(_,lim)
  given

def pieces_at(+ps: List<&2,G.ScalarPiece>,+other: List<&2,G.ScalarPiece>,+tail: String,+lim: Nat,+eq: {other == ps : List<&2,G.ScalarPiece>},
    decoded: Domain.Text(Size.output(ps),lim),grammar: G.valid(ps,SCon{Chr{34},tail})) ->
    Domain.Text(Size.output(other),lim) & G.valid(other,SCon{Chr{34},tail}):
  +move = Equal.sym(List<&2,G.ScalarPiece>,other,ps,eq)
  ((%move : Domain.Text(Size.output(_),lim); decoded),(%move : G.valid(_,SCon{Chr{34},tail}); grammar))

def source(+w: String,+s: String) -> String:
  w ++ SCon{Chr{34},s}

def body_form(+w: String,+ps: List<&2,G.ScalarPiece>,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+tail: String,
    same: {Quote.pieces(rs,plain) == ps : List<&2,G.ScalarPiece>}) ->
    {w ++ (Quote.spelling(rs,plain) ++ tail) == source(w,Read.body(ps,tail)) : String}:
  +given = Quote.pieces(rs,plain)
  +gs = G.glyphs(given)
  +lead = Span.spelling(gs,"\"")
  +body = Read.body(given,tail)
  +out = source(w,Read.body(ps,tail))
  Equal.trans(String,w ++ (Quote.spelling(rs,plain) ++ tail),source(w,body),out,
    Equal.cong(String,String,s => source(w,s),lead ++ tail,body,Prefix.appended(gs,tail)),
    Equal.cong(List<&2,G.ScalarPiece>,String,x => source(w,Read.body(x,tail)),given,ps,same))

def replay(+w: String,+s: String,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+tail: String,+lim: Nat,
    cap: N.le(lim,L.pow2(32n)),white: Scan.Oks(~J.is_ws,Domain.codes(w)),
    +eq: {w ++ (Quote.spelling(rs,plain) ++ tail) == s : String},input: Domain.Text(s,lim),wire: Quote.WireParts(rs),ascii: Quote.RawAscii(rs,plain),
    grammar: Grammar.valid(rs,plain,Look.bytes(tail)),
    hints: Domain.Text(Quote.text(rs,plain),lim) & G.valid(Quote.pieces(rs,plain),SCon{Chr{34},tail})) -> Agreement(s):
  (out,chars) = hints
  +t = w ++ (Quote.spelling(rs,plain) ++ tail)
  +e = Equal.sym(String,t,s,eq)
  transport(s,t,e,Suffix.document(w,rs,plain,tail,lim,cap,white,input_at(s,t,lim,e,input),out,wire,ascii,chars,grammar))

def finish(+w: String,+ps: List<&2,G.ScalarPiece>,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+input: Domain.Text(source(w,Read.body(ps,tail)),lim),
    output: Domain.Text(Size.output(ps),lim),str_grammar: G.valid(ps,SCon{Chr{34},tail}),
    packed: Packed.Partition<ps,tail>) -> Agreement(source(w,Read.body(ps,tail))):
  Packed.Partition{+rs,+plain,+same,rank,wire,ascii,grammar} = packed
  +src = source(w,Read.body(ps,tail))
  replay(w,src,rs,plain,tail,lim,cap,white,body_form(w,ps,rs,plain,tail,same),input,wire,ascii,grammar,
    pieces_at(ps,Quote.pieces(rs,plain),tail,lim,same,output,str_grammar))

def payload_and_finish(+w: String,+ps: List<&2,G.ScalarPiece>,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+input: Domain.Text(source(w,Read.body(ps,tail)),lim),
    raw: Utf8.scalars(Read.body(ps,tail)),fit: N.lt(Nat.add(Size.size(source(w,Read.body(ps,tail))),3n),lim),packed: Packed.Partition<ps,tail>,
    pair: Copy.Dup(G.valid(ps,SCon{Chr{34},tail}))) -> Agreement(source(w,Read.body(ps,tail))):
  (for_output,for_string) = pair
  finish(w,ps,tail,lim,cap,white,input,Payload.payload(w,ps,tail,lim,raw,fit,for_output),for_string,packed)

def good_at(+w: String,+ps: List<&2,G.ScalarPiece>,+tail: String,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(w)),+input: Domain.Text(source(w,Read.body(ps,tail)),lim),
    witness: Copy.Dup(G.valid(ps,SCon{Chr{34},tail}))) -> Agreement(source(w,Read.body(ps,tail))):
  (+scalars,+fit) = input
  (for_packed,other) = witness
  +s = Read.body(ps,tail)
  +open : String = SCon{Chr{34},s}
  +raw = Look.scalar_tail(34,s,Packed.drop_scalars(w,open,scalars))
  payload_and_finish(w,ps,tail,lim,cap,white,(scalars,fit),raw,fit,Packed.partition(ps,tail,raw,for_packed),
    Copy.valid(ps,SCon{Chr{34},tail},other))

def recognized(+w: String,+s: String,+ps: List<&2,G.ScalarPiece>,+tail: String,+lim: Nat,cap: N.le(lim,L.pow2(32n)),
    white: Scan.Oks(~J.is_ws,Domain.codes(w)),input: Domain.Text(source(w,s),lim),
    +form: {s == Read.body(ps,tail) : String},valid: G.valid(ps,SCon{Chr{34},tail})) -> Agreement(source(w,s)):
  +a = source(w,s)
  +b = source(w,Read.body(ps,tail))
  +e = Equal.cong(String,String,x => source(w,x),s,Read.body(ps,tail),form)
  transport(a,b,e,good_at(w,ps,tail,lim,cap,white,input_at(a,b,lim,e,input),Copy.valid(ps,SCon{Chr{34},tail},valid)))
