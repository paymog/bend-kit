import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-whitespace-proof.bend as Space
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-container-punctuation-proof.bend as Punct
import ./json-container-evidence-proof.bend as Evidence
import ./json-punctuation-wire-proof.bend as Missing
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-valid.bend as Domain
import ./json-string-grammar-proof.bend as G
import ./json-quoted-prefix-proof.bend as Quote
import ./json-quote-packed-partition-proof.bend as Split
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-packed-string-trace-proof.bend as Trace
import ./json-key-wire-proof.bend as Layout
import ./json-key-agreement-proof.bend as Key
import ./json-quote-string-failure-proof.bend as Fail
import ./json-string-key-reject-proof.bend as Text
import ./json-packed-key-reject-proof.bend as Packed
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./json-replay-trace-cost-proof.bend as Cost

type Rejected<-s: String,-o: U32,-floor: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,-i: U32,-d: U32,-stack: List<&1,Ref.Open>> is Type:
  Rejected{ticks: Nat,enough: N.le(floor,ticks),string: Fail.Failure<String,J.key(P.Cur{s,o,String.length(s)})>,
    packed: {Space.run(ticks,g,t,n,Ref.BKey{i,stack},d) == None{} : Maybe<&1,Ref.Val>}}

def ready(+p: String,+s: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    white: Token.All(~J.is_ws,p),cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i)) -> Scan.Cur(List.append(&2,U32,Domain.codes(p),Wire.bytes(s)),t,n,i):
  %Space.codes(p,s,white) : Scan.Cur(_,t,n,i)
  cur

def no_quote(+p: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +white: Scan.Oks(~J.is_ws,Domain.codes(p)),+stop: Suffix.nonspace(s),+valid: Utf8.scalars(s),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),fault: Copy.Dup(Punct.Missing<34,s>)) -> Rejected<p ++ s,o,f,g,t,n,i,d,stack>:
  (for_string,for_packed) = fault
  +pre = Domain.codes(p)
  +r = Wire.bytes(s)
  Rejected{1n+f,N.le_succ(f),Text.no_open(p,s,o,String.length(p ++ s),Space.chars_ok(p,white),Suffix.string_stop(s,stop),for_string),
    Packed.no_key(pre,r,f,g,t,n,i,d,stack,ready(p,s,t,n,i,Space.chars_ok(p,white),cur),Space.bytes_ok(p,Space.chars_ok(p,white)),cap,
      Suffix.wire_stop(s,Suffix.string_stop(s,stop),valid),Missing.absent(s,34,{==},valid,for_packed),Evidence.octets(s,valid))}

def malformed(+p: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),+white: Scan.Oks(~J.is_ws,Domain.codes(p)),valid: Utf8.scalars(s),
    fit: N.lt(Nat.add(U32.to_nat(o),String.length(p ++ SCon{Chr{34},s})),lim),
    cur: Scan.Cur(Wire.bytes(p ++ SCon{Chr{34},s}),t,n,i),fault: Copy.Dup(Read.BadPath<s>)) -> Rejected<p ++ SCon{Chr{34},s},o,f,g,t,n,i,d,stack>:
  (a,b) = fault
  +q : String = SCon{Chr{34},s}
  Rejected{1n+f,N.le_succ(f),Text.bad_string(p,s,o,lim,cap,Space.chars_ok(p,white),fit,a),
    Packed.bad_string(Domain.codes(p),s,f,g,t,n,i,d,stack,ready(p,q,t,n,i,Space.chars_ok(p,white),cur),
      Space.bytes_ok(p,Space.chars_ok(p,white)),room,valid,b)}

def colon_source(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String) -> String:
  p ++ (Quote.quote(ps) ++ (q ++ s))

def missing_colon_at(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,
    +n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    +before: Scan.Oks(~J.is_ws,Domain.codes(p)),+after: Scan.Oks(~J.is_ws,Domain.codes(q)),+stop: Suffix.nonspace(s),+valid: Utf8.scalars(s),
    grammar: G.valid(ps,SCon{Chr{34},q ++ s}),fit: N.lt(Nat.add(U32.to_nat(o),String.length(colon_source(p,ps,q,s))),lim),
    cur: Scan.Cur(Wire.bytes(colon_source(p,ps,q,s)),t,n,i),fault: Copy.Dup(Punct.Missing<58,s>),
    split: Split.Partition<ps,q ++ s>) -> Rejected<colon_source(p,ps,q,s),o,f,g,t,n,i,d,stack>:
  (a,b) = fault
  Split.Partition{+rs,+plain,same,rank,wire,ascii,packed_grammar} = split
  +r = q ++ s
  +body = Read.body(ps,r)
  +pre = Domain.codes(p)
  +post = Domain.codes(q)
  +xs = Wire.bytes(s)
  +already = Wire.bytes(r)
  +target = List.append(&2,U32,post,xs)
  +p_eq = Space.codes(q,s,Space.chars_ok(q,after))
  +runs = Grammar.runs(rs)
  +body_bytes = Trace.wire(runs,plain,target)
  +full = List.append(&2,U32,pre,34 <> body_bytes)
  +rank_at = Equal.trans(List<&2,U32>,Wire.bytes(body),Trace.wire(runs,plain,already),body_bytes,rank,
    Equal.cong(List<&2,U32>,List<&2,U32>,x => Trace.wire(runs,plain,x),already,target,p_eq))
  +eq = Layout.opening(p,Quote.quote(ps) ++ r,body,body_bytes,Space.chars_ok(p,before),Quote.spelling(ps,r),rank_at)
  +start = Key.cursor_at(Wire.bytes(colon_source(p,ps,q,s)),full,t,n,i,eq,cur)
  packed_at = Key.grammar_at(rs,plain,already,target,p_eq,packed_grammar)
  +cost : Nat = 2n+Trace.fuel(runs,0n)
  enough : N.le(f,1n+Trace.fuel(runs,1n+f)) =
    (%Equal.sym(Nat,1n+Trace.fuel(runs,1n+f),Nat.add(cost,f),Cost.key(runs,f)) : N.le(f,_); N.le_add_left(f,cost))
  Rejected{1n+Trace.fuel(runs,1n+f),enough,
    Text.no_colon(p,ps,q,s,o,lim,cap,Space.chars_ok(p,before),Space.chars_ok(q,after),Suffix.string_stop(s,stop),a,grammar,fit),
    Packed.after_key(pre,rs,plain,post,xs,f,g,t,n,i,d,stack,start,
      Space.bytes_ok(p,Space.chars_ok(p,before)),Space.bytes_ok(q,Space.chars_ok(q,after)),room,packed_at,
      Suffix.wire_stop(s,Suffix.string_stop(s,stop),valid),Missing.absent(s,58,{==},valid,b),Evidence.octets(s,valid))}

def missing_colon(+p: String,+ps: List<&2,G.ScalarPiece>,+q: String,+s: String,+o: U32,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,
    +n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,+lim: Nat,cap: N.le(lim,L.pow2(32n)),room: N.le(U32.to_nat(n),g),
    before: Scan.Oks(~J.is_ws,Domain.codes(p)),after: Scan.Oks(~J.is_ws,Domain.codes(q)),stop: Suffix.nonspace(s),
    +valid: Utf8.scalars(colon_source(p,ps,q,s)),fit: N.lt(Nat.add(U32.to_nat(o),String.length(colon_source(p,ps,q,s))),lim),
    cur: Scan.Cur(Wire.bytes(colon_source(p,ps,q,s)),t,n,i),fault: Copy.Dup(Punct.Missing<58,s>),
    grammar: Copy.Dup(G.valid(ps,SCon{Chr{34},q ++ s}))) -> Rejected<colon_source(p,ps,q,s),o,f,g,t,n,i,d,stack>:
  (a,b) = grammar
  +r = q ++ s
  +body = Read.body(ps,r)
  +form = Quote.spelling(ps,r)
  +scalars : Utf8.scalars(p ++ SCon{Chr{34},body}) = (%form : Utf8.scalars(p ++ _); valid)
  +inside = Wire.scalar_tail(34,body,Split.drop_scalars(p,SCon{Chr{34},body},scalars))
  +tail = Split.drop_scalars(q,s,Split.drop_scalars(Quote.quote(ps),r,Split.drop_scalars(p,Quote.quote(ps) ++ r,valid)))
  missing_colon_at(p,ps,q,s,o,f,g,t,n,i,d,stack,lim,cap,room,before,after,stop,tail,a,fit,cur,fault,Split.partition(ps,r,inside,b))
