import Base
import ./json.bend as J
import ./json-string-key-prefix-proof.bend as Text
import ./json-token-proof.bend as Token
import ./json-quoted-prefix-proof.bend as Quote
import ./json-string-grammar-proof.bend as G
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-whitespace-proof.bend as Space
import ./json-valid.bend as Domain
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-escape-grammar-proof.bend as Grammar

def after(+p: String,+s: String,white: Token.All(~J.is_ws,p)) ->
    {Wire.bytes(Text.tail(p,s)) == List.append(&2,U32,Domain.codes(p),58 <> Wire.bytes(s)) : List<&2,U32>}:
  Space.codes(p,SCon{Chr{58},s},white)

# Transport the suffix separately so the kernel never unfolds the entire byte cursor (bendlang/bend#1071).
def opening(+p: String,+q: String,+raw: String,+tail: List<&2,U32>,
    white: Token.All(~J.is_ws,p),spelling: {q == SCon{Chr{34},raw} : String},rank: {Wire.bytes(raw) == tail : List<&2,U32>}) ->
    {Wire.bytes(p ++ q) == List.append(&2,U32,Domain.codes(p),34 <> tail) : List<&2,U32>}:
  +pre = Domain.codes(p)
  %Equal.sym(String,q,SCon{Chr{34},raw},spelling) : {Wire.bytes(p ++ _) == List.append(&2,U32,pre,34 <> tail) : List<&2,U32>}
  Equal.trans(List<&2,U32>,Wire.bytes(p ++ SCon{Chr{34},raw}),List.append(&2,U32,pre,34 <> Wire.bytes(raw)),List.append(&2,U32,pre,34 <> tail),
    Space.codes(p,SCon{Chr{34},raw},white),Equal.cong(List<&2,U32>,List<&2,U32>,r => List.append(&2,U32,pre,34 <> r),Wire.bytes(raw),tail,rank))

def source(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,
    white: Token.All(~J.is_ws,p),post: {Wire.bytes(Text.tail(q,s)) == List.append(&2,U32,Domain.codes(q),58 <> Wire.bytes(s)) : List<&2,U32>},
    rank: {Wire.bytes(Read.body(ps,Text.tail(q,s))) == Trace.wire(Grammar.runs(rs),plain,Wire.bytes(Text.tail(q,s))) : List<&2,U32>}) ->
    {Wire.bytes(Text.source(p,ps,q,s)) == List.append(&2,U32,Domain.codes(p),34 <>
      Trace.wire(Grammar.runs(rs),plain,List.append(&2,U32,Domain.codes(q),58 <> Wire.bytes(s)))) : List<&2,U32>}:
  +r = Text.tail(q,s)
  +a = Wire.bytes(r)
  +b = List.append(&2,U32,Domain.codes(q),58 <> Wire.bytes(s))
  +runs = Grammar.runs(rs)
  +rest = Read.body(ps,r)
  opening(p,Quote.quote(ps) ++ r,rest,Trace.wire(runs,plain,b),white,Quote.spelling(ps,r),
    Equal.trans(List<&2,U32>,Wire.bytes(rest),Trace.wire(runs,plain,a),Trace.wire(runs,plain,b),rank,
      Equal.cong(List<&2,U32>,List<&2,U32>,x => Trace.wire(runs,plain,x),a,b,post)))
