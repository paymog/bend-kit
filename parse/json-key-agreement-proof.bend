import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-whitespace-proof.bend as Space
import ./json-string-key-prefix-proof.bend as Text
import ./json-packed-key-prefix-proof.bend as Packed
import ./json-packed-container-space-proof.bend as White
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-string-grammar-proof.bend as G
import ./json-quoted-prefix-proof.bend as Quote
import ./json-quote-packed-partition-proof.bend as Split
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-key-wire-proof.bend as Layout
import ./json-key-payload-proof.bend as Payload
import ./json-quote-payload-size-proof.bend as Size
import ./json-quote-payload-domain-proof.bend as Bound
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-grammar-copy-proof.bend as Copy
import ../encoding/utf8-spec.bend as Utf8
import ./json-replay-key-prefix-proof.bend as Prefix
import ./json-replay-trace-cost-proof.bend as Cost
import ./json-replay-values-proof.bend as V
import ./json-string-progress-proof.bend as Progress
import ./json-reference.bend as Project
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Matched<-s: String,-o: U32,-fuel: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32,-d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,-tail: String> is Type:
  Matched{head: String,form: {s == head ++ tail : String},cost: Nat,charge: N.le(cost,Scan.len(Wire.bytes(head))),
    key: V.Name,j: U32,text: String,at: Scan.Cur(Wire.bytes(tail),t,n,j),key_text: {Payload.text(Project.value(Ref.Str{V.name(key)})) == text : String},
    cursor: P.Cur,string: {J.key(P.Cur{s,o,String.length(s)}) == P.Ok{text,cursor} : P.Res<String>},
    next: {cursor == P.Cur{tail,P.off(Progress.consume(head,tail,o)),String.length(tail)} : P.Cur},
    packed: {Space.run(Nat.add(cost,Nat.sub(fuel,cost)),g,t,n,Ref.BKey{i,Ref.OObj{seen} <> up},d) ==
      Space.run(Nat.sub(fuel,cost),g,t,n,Ref.BValue{j,Ref.OKey{seen,V.name(key)} <> up},d) : Maybe<&1,Ref.Val>}}

# Abstract the cursor and key before checking the dependent continuation (bendlang/bend#1071).
def matched(+s: String,+o: U32,+fuel: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,+tail: String,+head: String,
    form: {s == head ++ tail : String},+cost: Nat,charge: N.le(cost,Scan.len(Wire.bytes(head))),+key: V.Name,+j: U32,+text: String,
    at: Scan.Cur(Wire.bytes(tail),t,n,j),decoded: {Payload.text(Project.value(Ref.Str{V.name(key)})) == text : String},
    +cursor: P.Cur,string: {J.key(P.Cur{s,o,String.length(s)}) == P.Ok{text,cursor} : P.Res<String>},
    next: {cursor == P.Cur{tail,P.off(Progress.consume(head,tail,o)),String.length(tail)} : P.Cur},
    packed: {Space.run(Nat.add(cost,Nat.sub(fuel,cost)),g,t,n,Ref.BKey{i,Ref.OObj{seen} <> up},d) ==
      Space.run(Nat.sub(fuel,cost),g,t,n,Ref.BValue{j,Ref.OKey{seen,V.name(key)} <> up},d) : Maybe<&1,Ref.Val>}) ->
    Matched<s,o,fuel,g,t,n,i,d,seen,up,tail>:
  Matched{head,form,cost,charge,key,j,text,at,decoded,cursor,string,next,packed}

def move_key(+s: String,+o: U32,+k: String,+a: P.Cur,+b: P.Cur,
    read: {J.key(P.Cur{s,o,String.length(s)}) == P.Ok{k,a} : P.Res<String>},next: {a == b : P.Cur}) ->
    {J.key(P.Cur{s,o,String.length(s)}) == P.Ok{k,b} : P.Res<String>}:
  Equal.trans(P.Res<String>,J.key(P.Cur{s,o,String.length(s)}),P.Ok{k,a},P.Ok{k,b},read,
    Equal.cong(P.Cur,P.Res<String>,c => P.Ok{k,c},a,b,next))

def cursor_at(+a: List<&2,U32>,+b: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    eq: {a == b : List<&2,U32>},cur: Scan.Cur(a,t,n,i)) -> Scan.Cur(b,t,n,i):
  %eq : Scan.Cur(_,t,n,i)
  cur

def grammar_at(+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+a: List<&2,U32>,+b: List<&2,U32>,
    eq: {a == b : List<&2,U32>},grammar: Grammar.valid(rs,plain,a)) -> Grammar.valid(rs,plain,b):
  %eq : Grammar.valid(rs,plain,_)
  grammar

def paid_by(+s: String,+h: String,+tail: String,+k: Nat,+layout: List<&2,U32>,form: {h ++ tail == s : String},
    wire: {Wire.bytes(s) == layout : List<&2,U32>},enough: N.le(Nat.add(k,Scan.len(Wire.bytes(tail))),Scan.len(layout))) ->
    N.le(k,Scan.len(Wire.bytes(h))):
  +on_source : N.le(Nat.add(k,Scan.len(Wire.bytes(tail))),Scan.len(Wire.bytes(s))) =
    (%Equal.sym(List<&2,U32>,Wire.bytes(s),layout,wire) : N.le(Nat.add(k,Scan.len(Wire.bytes(tail))),Scan.len(_)); enough)
  Cost.charge(h,tail,k,(%Equal.sym(String,h ++ tail,s,form) : N.le(Nat.add(k,Scan.len(Wire.bytes(tail))),Scan.len(Wire.bytes(_))); on_source))

def packed_key(+pre: List<&2,U32>,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+post: List<&2,U32>,+tail: List<&2,U32>,
    +f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,pre,34 <> Trace.wire(Grammar.runs(rs),plain,List.append(&2,U32,post,58 <> tail))),t,n,i),
    before: Scan.Oks(~Ref.is_ws,pre),after: Scan.Oks(~Ref.is_ws,post),+cap: N.le(U32.to_nat(n),g),
    good: Grammar.valid(rs,plain,List.append(&2,U32,post,58 <> tail))) ->
    {Space.run(Nat.add(2n+Trace.fuel(Grammar.runs(rs),0n),f),g,t,n,Ref.BKey{i,Ref.OObj{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(post,Trace.advance(Grammar.runs(rs),plain,U32.add(White.after(pre,i),1))),1),
        Ref.OKey{seen,V.name(V.Name{Grammar.runs(rs),plain})} <> up},d) : Maybe<&1,Ref.Val>}:
  +runs = Grammar.runs(rs)
  +j = U32.add(White.after(post,Trace.advance(runs,plain,U32.add(White.after(pre,i),1))),1)
  -again : Ref.Sb = Ref.BValue{j,Ref.OKey{seen,V.name(V.Name{runs,plain})} <> up}
  %Cost.key(runs,f) : {Space.run(_,g,t,n,Ref.BKey{i,Ref.OObj{seen} <> up},d) == Space.run(f,g,t,n,again,d) : Maybe<&1,Ref.Val>}
  Packed.replay(pre,rs,plain,post,tail,f,g,t,n,i,d,seen,up,cur,before,after,cap,good)

def replay(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+tail: String,+o: U32,+fuel: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),+room: N.le(U32.to_nat(n),g),
    +before: Scan.Oks(~J.is_ws,Domain.codes(p)),+after: Scan.Oks(~J.is_ws,Domain.codes(q)),
    good: G.valid(ps,SCon{Chr{34},Text.tail(q,tail)}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(Text.source(p,ps,q,tail))),lim),
    input: Scan.Cur(Wire.bytes(Text.source(p,ps,q,tail)),t,n,i),out: Domain.Text(Size.output(ps),lim),
    split: Split.Partition<ps,Text.tail(q,tail)>) -> Matched<Text.source(p,ps,q,tail),o,fuel,g,t,n,i,d,seen,up,tail>:
  Split.Partition{+rs,+plain,same,rank,wire,ascii,grammar} = split
  +b = Wire.bytes(tail)
  +pre = Domain.codes(p)
  +post = Domain.codes(q)
  +r = Text.tail(q,tail)
  +runs = Grammar.runs(rs)
  +end = List.append(&2,U32,post,58 <> b)
  +inside = Trace.wire(runs,plain,end)
  +open : List<&2,U32> = 34 <> inside
  +post_eq = Layout.after(q,tail,Space.chars_ok(q,after))
  +source = Text.source(p,ps,q,tail)
  +layout : List<&2,U32> = List.append(&2,U32,pre,open)
  +wire_eq : {Wire.bytes(source) == layout : List<&2,U32>} = Layout.source(p,ps,q,tail,rs,plain,Space.chars_ok(p,before),post_eq,rank)
  +start = cursor_at(Wire.bytes(source),layout,t,n,i,wire_eq,input)
  +start_quote = White.after(pre,i)
  +start_body = U32.add(start_quote,1)
  +after_quote = Trace.advance(runs,plain,start_body)
  +colon = White.after(post,after_quote)
  +ready = Scan.cur.next(58,b,t,n,colon,Trace.skip(post,58 <> b,t,n,after_quote,
    Trace.finish_cursor(runs,plain,end,t,n,start_body,Scan.cur.next(34,inside,t,n,start_quote,Trace.skip(pre,open,t,n,i,start)))))
  +k = Text.quote_at(p,ps,r,o)
  +next = Text.colon(q,tail,Text.after_quote(ps,r,P.off(k)))
  good_at = grammar_at(rs,plain,Wire.bytes(r),end,post_eq,grammar)
  +h : String = Prefix.head(p,ps,q)
  +step : Nat = 2n+Trace.fuel(runs,0n)
  +form : {h ++ tail == source : String} = Prefix.form(p,ps,q,tail)
  +key : V.Name = V.Name{runs,plain}
  charge : N.le(step,Scan.len(Wire.bytes(h))) = paid_by(source,h,tail,step,layout,form,wire_eq,Cost.key_min(runs,plain,pre,post,b))
  +j : U32 = U32.add(colon,1)
  +name : String = Quote.text(ps)
  matched(source,o,fuel,g,t,n,i,d,seen,up,tail,h,Equal.sym(String,h ++ tail,source,form),step,charge,key,j,name,ready,
    Payload.with_spelling(rs,plain,ps,lim,cap,same,ascii,out),
    next,Text.replay(p,ps,q,tail,o,lim,cap,Space.chars_ok(p,before),Space.chars_ok(q,after),good,fit),Prefix.cursor(p,ps,q,tail,o),
    packed_key(pre,rs,plain,post,b,Nat.sub(fuel,step),g,t,n,i,d,seen,up,start,Space.bytes_ok(p,Space.chars_ok(p,before)),Space.bytes_ok(q,Space.chars_ok(q,after)),room,good_at))

def decoded(+p: String,+ps: List<&2,G.ScalarPiece>,+r: String,+lim: Nat,+raw: Utf8.scalars(Read.body(ps,r)),
    bound: N.lt(Nat.add(Size.size(p ++ SCon{Chr{34},Read.body(ps,r)}),3n),lim),
    proofs: Copy.Dup(G.valid(ps,SCon{Chr{34},r}))) -> Domain.Text(Size.output(ps),lim) & Split.Partition<ps,r>:
  (output,packed) = proofs
  (Bound.payload(p,ps,r,lim,raw,bound,output),Split.partition(ps,r,raw,packed))

def with_decoded(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+tail: String,+o: U32,+fuel: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    before: Scan.Oks(~J.is_ws,Domain.codes(p)),after: Scan.Oks(~J.is_ws,Domain.codes(q)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Text.source(p,ps,q,tail))),lim),
    src: Scan.Cur(Wire.bytes(Text.source(p,ps,q,tail)),t,n,i),
    grammar: G.valid(ps,SCon{Chr{34},Text.tail(q,tail)}),
    out: Domain.Text(Size.output(ps),lim) & Split.Partition<ps,Text.tail(q,tail)>) -> Matched<Text.source(p,ps,q,tail),o,fuel,g,t,n,i,d,seen,up,tail>:
  (output,part) = out
  replay(p,ps,q,tail,o,fuel,g,t,n,i,d,seen,up,lim,cap,room,before,after,grammar,fit,src,output,part)

def recognized(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+tail: String,+o: U32,+fuel: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    seen: List<&1,Bytes.Bytes & Ref.Val>,up: List<&1,Ref.Open>,+lim: Nat,+cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    before: Scan.Oks(~J.is_ws,Domain.codes(p)),after: Scan.Oks(~J.is_ws,Domain.codes(q)),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(Text.source(p,ps,q,tail))),lim),
    src: Scan.Cur(Wire.bytes(Text.source(p,ps,q,tail)),t,n,i),+input: Domain.Text(Text.source(p,ps,q,tail),lim),
    grammar: Copy.Dup(G.valid(ps,SCon{Chr{34},Text.tail(q,tail)}))) -> Matched<Text.source(p,ps,q,tail),o,fuel,g,t,n,i,d,seen,up,tail>:
  (+valid,+wire_fit) = input
  (reader,rest) = grammar
  +r = Text.tail(q,tail)
  +body = Read.body(ps,r)
  +quoted : String = SCon{Chr{34},body}
  +form = Quote.spelling(ps,r)
  +scalars : Utf8.scalars(p ++ quoted) = (%form : Utf8.scalars(p ++ _); valid)
  +bound : N.lt(Nat.add(Size.size(p ++ quoted),3n),lim) = (%form : N.lt(Nat.add(Size.size(p ++ _),3n),lim); wire_fit)
  +raw = Wire.scalar_tail(34,body,Split.drop_scalars(p,quoted,scalars))
  with_decoded(p,ps,q,tail,o,fuel,g,t,n,i,d,seen,up,lim,cap,room,before,after,fit,src,reader,
    decoded(p,ps,r,lim,raw,bound,Copy.valid(ps,SCon{Chr{34},r},rest)))
