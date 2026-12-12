import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-reference.bend as Project
import ./json-container-proof.bend as Cur
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-token-proof.bend as Token
import ./json-number-string-proof.bend as Bound
import ./json-quoted-prefix-proof.bend as Text
import ./json-quote-recognize-proof.bend as Read
import ./json-string-grammar-proof.bend as G
import ./json-quote-packed-partition-proof.bend as Split
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-packed-quoted-prefix-proof.bend as Packed
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-key-payload-proof.bend as Payload
import ./json-key-agreement-proof.bend as Key
import ./json-key-wire-proof.bend as Layout
import ./json-quote-payload-size-proof.bend as Size
import ./json-replay-values-proof.bend as V
import ./json-replay-trace-cost-proof.bend as Cost
import ./json-string-progress-proof.bend as Progress
import ./json-replay-key-prefix-proof.bend as Normalize
import ./json-replay-leaf-proof.bend as Leaf
import ../json/scan-proof.bend as Scan
import ../bytes/append-proof.bend as Offset
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def source(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String) -> String:
  p ++ (Text.quote(ps) ++ s)

def head(+p: String,+ps: List<&2,G.ScalarPiece>) -> String:
  p ++ Text.quote(ps)

def head_form(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String) -> {head(p,ps) ++ s == source(p,ps,s) : String}:
  Token.append_assoc(p,Text.quote(ps),s)

def string_end(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32) -> P.Cur:
  +text = Text.quote(ps) ++ s
  +mid = Cur.at(p,text,o,String.length(source(p,ps,s)))
  Token.advance(Text.quote(ps),s,P.off(mid),P.fuel(mid))

def string(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),good: G.valid(ps,SCon{Chr{34},s}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(source(p,ps,s))),lim)) ->
    {J.open(P.Cur{source(p,ps,s),o,String.length(source(p,ps,s))}) == P.Ok{P.Leaf{J.Str{Text.text(ps)}},string_end(p,ps,s,o)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +src = source(p,ps,s)
  +prefix = Text.quote(ps)
  +text = prefix ++ s
  +n = String.length(src)
  +mid = Cur.at(p,text,o,n)
  +i = P.off(mid)
  +k = P.fuel(mid)
  +step : P.Step<J.Val,J.Fr> = P.Leaf{J.Str{Text.text(ps)}}
  +end = string_end(p,ps,s,o)
  +room = Bound.fit_after(p,text,o,n,lim,cap,fit)
  +fuel : {k == String.length(text) : Nat} = Text.remaining(p,text,o)
  +bare = Text.at_fuel(ps,s,i,k,lim,cap,fuel,good,room)
  +at = Token.advance(p,text,o,n)
  +before = Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{src,o,n}),Space.string_body(at),Space.string_body(mid),
    Space.string_open(p,text,o,n,Space.chars_ok(p,white),{==}),
    Equal.cong(P.Cur,P.Res<P.Step<J.Val,J.Fr>>,x => Space.string_body(x),at,mid,Equal.sym(P.Cur,mid,at,Text.cursor(p,text,o,n))))
  +here = Space.string_open(SNil{},text,i,k,Unit{},{==})
  Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,J.open(P.Cur{src,o,n}),Space.string_body(mid),P.Ok{step,end},before,
    Equal.trans(P.Res<P.Step<J.Val,J.Fr>>,Space.string_body(mid),J.open(mid),P.Ok{step,end},
      Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,J.open(mid),Space.string_body(mid),here),bare))

type QuotedLeaf<-s: String,-head: String,-tail: String,-o: U32,-f: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32,-d: U32,-up: List<&1,Ref.Open>,-cursor: P.Cur> is Type:
  QuotedLeaf{cost: Nat,charge: N.le(cost,Scan.len(Wire.bytes(head))),key: V.Name,text: J.Val,j: U32,at: Scan.Cur(Wire.bytes(tail),t,n,j),
    payload: {Project.value(Ref.Str{V.name(key)}) == text : J.Val},
    parsed: {J.open(P.Cur{s,o,String.length(s)}) == P.Ok{P.Leaf{text},cursor} : P.Res<P.Step<J.Val,J.Fr>>},
    replay: {Space.run(Nat.add(cost,Nat.sub(f,cost)),g,t,n,Ref.BValue{i,up},d) ==
      Space.run(Nat.sub(f,cost),g,t,n,Ref.BAfter{Ref.Str{V.name(key)},j,up},d) : Maybe<&1,Ref.Val>}}

def replay(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +lim: Nat,+cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),
    good: G.valid(ps,SCon{Chr{34},s}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(source(p,ps,s))),lim),
    cur: Scan.Cur(Wire.bytes(source(p,ps,s)),t,n,i),out: Domain.Text(Size.output(ps),lim),part: Split.Partition<ps,s>) ->
    QuotedLeaf<source(p,ps,s),head(p,ps),s,o,f,g,t,n,i,d,up,string_end(p,ps,s,o)>:
  Split.Partition{+rs,+plain,same,rank,wire,ascii,grammar} = part
  +a = Domain.codes(p)
  +tail = Wire.bytes(s)
  +runs = Grammar.runs(rs)
  +body = Trace.wire(runs,plain,tail)
  +open : List<&2,U32> = 34 <> body
  +j = Offset.advance(Scan.len(a),i)
  +k = U32.add(j,1)
  +l = Trace.advance(runs,plain,k)
  +wire_eq : {Wire.bytes(source(p,ps,s)) == List.append(&2,U32,a,open) : List<&2,U32>} =
    Layout.opening(p,Text.quote(ps) ++ s,Read.body(ps,s),body,Space.chars_ok(p,white),Text.spelling(ps,s),rank)
  +start = Key.cursor_at(Wire.bytes(source(p,ps,s)),List.append(&2,U32,a,open),t,n,i,wire_eq,cur)
  +lead = Suffix.cursor_after(a,open,t,n,i,start)
  +inside = Scan.cur.next(34,body,t,n,j,lead)
  +end = Trace.finish_cursor(runs,plain,tail,t,n,k,inside)
  +cost : Nat = 1n+Trace.fuel(runs,0n)
  +fleft : Nat = Nat.sub(f,cost)
  +charge : N.le(cost,Scan.len(Wire.bytes(head(p,ps)))) =
    Key.paid_by(source(p,ps,s),head(p,ps),s,cost,List.append(&2,U32,a,open),head_form(p,ps,s),wire_eq,Cost.leading_min(runs,plain,a,tail))
  -from : Ref.Sb = Ref.BValue{i,up}
  -to : Ref.Sb = Ref.BAfter{Packed.value(rs,plain),l,up}
  QuotedLeaf{cost,charge,V.Name{runs,plain},J.Str{Text.text(ps)},l,end,
    Payload.value(rs,plain,ps,lim,cap,same,ascii,out),string(p,ps,s,o,lim,cap,white,good,fit),
    (%Cost.quote(runs,fleft) : {Space.run(_,g,t,n,from,d) == Space.run(fleft,g,t,n,to,d) : Maybe<&1,Ref.Val>};
      Packed.drive(a,rs,plain,tail,t,n,fleft,g,i,up,d,room,Space.bytes_ok(p,Space.chars_ok(p,white)),start,grammar))}

def cursor(+p: String,+ps: List<&2,G.ScalarPiece>,+s: String,+o: U32) ->
    {string_end(p,ps,s,o) == Leaf.dest(head(p,ps),s,o) : P.Cur}:
  +q = Text.quote(ps)
  +h = head(p,ps)
  +n = String.length(source(p,ps,s))
  +len = String.length(h ++ s)
  +e = string_end(p,ps,s,o)
  +b = Token.advance(h,s,o,n)
  +last = Token.advance(h,s,o,len)
  +dst = Progress.consume(h,s,o)
  +first : {e == b : P.Cur} =
    (%Text.cursor(p,q ++ s,o,n) : {Bound.advance_from(q,s,_) == b : P.Cur};
      Equal.sym(P.Cur,b,Bound.advance_from(q,s,Token.advance(p,q ++ s,o,n)),Bound.advance_append(p,q,s,o,n)))
  +length : {n == len : Nat} = Equal.cong(String,Nat,String.length,source(p,ps,s),h ++ s,
    Equal.sym(String,h ++ s,source(p,ps,s),head_form(p,ps,s)))
  +proof : {e == dst : P.Cur} = Equal.trans(P.Cur,e,b,dst,first,Equal.trans(P.Cur,b,last,dst,
    Equal.cong(Nat,P.Cur,x => Token.advance(h,s,o,x),n,len,length),Equal.sym(P.Cur,dst,last,Text.cursor(h,s,o,len))))
  Equal.trans(P.Cur,e,dst,Leaf.dest(h,s,o),proof,Normalize.as_tail(h,s,o))
