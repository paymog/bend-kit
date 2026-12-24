import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-valid.bend as Domain
import ./json-container-proof.bend as Cur
import ./json-container-delimiter-syntax-proof.bend as Syntax
import ./json-container-separator-reject-proof.bend as Reject
import ./json-container-punctuation-proof.bend as Punct
import ./json-container-evidence-proof.bend as Evidence
import ./json-quote-grammar-copy-proof.bend as Copy
import ./json-key-reject-agreement-proof.bend as Key
import ./json-punctuation-wire-proof.bend as Miss
import ./json-quote-string-failure-proof.bend as Fail
import ./json-suffix-agreement-proof.bend as Suffix
import ./json-whitespace-proof.bend as Space
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-container-space-proof.bend as White
import ./json-packed-container-route-proof.bend as Route
import ./json-packed-container-step-proof.bend as Step
import ./json-packed-container-next-proof.bend as Packed
import ../encoding/utf8-spec.bend as Utf8
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def before(+s: String,+o: U32) -> P.Cur:
  P.Cur{s,o,String.length(s)}

def next_text(+xs: List<&2,J.Val>,+v: J.Val,+s: String,+o: U32) -> P.Res<P.Step<J.Val,J.Fr>>:
  J.next(J.FArr{xs},v,before(s,o))

def next_bytes(+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,rv: Ref.Val,seen: List<&1,Ref.Val>,up: List<&1,Ref.Open>) -> Maybe<&1,Ref.Val>:
  Space.run(2n+f,g,t,n,Ref.BAfter{rv,i,Ref.OArr{seen} <> up},d)

type ArrayNext<-s: String,-o: U32,-vs: List<&2,J.Val>,-v: J.Val,-f: Nat,-g: Nat,-t: Tree.Tree<U32>,-n: U32,
    -i: U32,-d: U32,-rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>> is Type:
  NextItem{tail: String,cursor: P.Cur,j: U32,at: Scan.Cur(Wire.bytes(tail),t,n,j),
    text: {next_text(vs,v,s,o) == P.Ok{P.Open{J.FArr{v <> vs}},cursor} : P.Res<P.Step<J.Val,J.Fr>>},
    packed: {next_bytes(f,g,t,n,i,d,rv,seen,up) == Space.run(f,g,t,n,Ref.BValue{j,Ref.OArr{rv <> seen} <> up},d) : Maybe<&1,Ref.Val>}}
  ClosedArray{tail: String,cursor: P.Cur,j: U32,at: Scan.Cur(Wire.bytes(tail),t,n,j),
    text: {next_text(vs,v,s,o) == P.Ok{P.Leaf{J.Arr{List.reverse(&2,J.Val,v <> vs)}},cursor} : P.Res<P.Step<J.Val,J.Fr>>},
    packed: {next_bytes(f,g,t,n,i,d,rv,seen,up) ==
      Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{List.reverse(&1,Ref.Val,rv <> seen)},j,up},U32.sub(d,1)) : Maybe<&1,Ref.Val>}}
  BadArray{text: Fail.Failure<P.Step<J.Val,J.Fr>,next_text(vs,v,s,o)>,packed: {next_bytes(f,g,t,n,i,d,rv,seen,up) == None{} : Maybe<&1,Ref.Val>}}

def next_cursor(+p: List<&2,U32>,+h: U32,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,
    cur: Scan.Cur(List.append(&2,U32,p,h <> xs),t,n,i)) -> Scan.Cur(xs,t,n,U32.add(White.after(p,i),1)):
  Scan.cur.next(h,xs,t,n,White.after(p,i),Trace.skip(p,h <> xs,t,n,i,cur))

def more(+p: String,+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ SCon{Chr{44},s}),t,n,i)) -> ArrayNext<p ++ SCon{Chr{44},s},o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  +r : String = SCon{Chr{44},s}
  +q = Domain.codes(p)
  +b = Wire.bytes(s)
  +len = String.length(p ++ r)
  +k = Cur.after(s,Cur.at(p,r,o,len))
  +start = Key.ready(p,r,t,n,i,Space.chars_ok(p,white),cur)
  NextItem{s,k,U32.add(White.after(q,i),1),next_cursor(q,44,b,t,n,i,start),Cur.arr_more(vs,v,p,s,o,len,Space.chars_ok(p,white)),
    Packed.array_more(q,b,f,g,t,n,i,d,rv,seen,up,start,Space.bytes_ok(p,Space.chars_ok(p,white)),cap)}

def close(+p: String,+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ SCon{Chr{93},s}),t,n,i)) -> ArrayNext<p ++ SCon{Chr{93},s},o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  +r : String = SCon{Chr{93},s}
  +q = Domain.codes(p)
  +b = Wire.bytes(s)
  +len = String.length(p ++ r)
  +k = Cur.after(s,Cur.at(p,r,o,len))
  +start = Key.ready(p,r,t,n,i,Space.chars_ok(p,white),cur)
  ClosedArray{s,k,U32.add(White.after(q,i),1),next_cursor(q,93,b,t,n,i,start),Cur.arr_close(vs,v,p,s,o,len,Space.chars_ok(p,white)),
    Packed.array_close(q,b,f,g,t,n,i,d,rv,seen,up,start,Space.bytes_ok(p,Space.chars_ok(p,white)),cap)}

def reject(+p: String,+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),+valid: Utf8.scalars(s),+stop: Suffix.nonspace(s),
    comma: Copy.Dup(Punct.Missing<44,s>),end: Copy.Dup(Punct.Missing<93,s>)) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,next_text(vs,v,p ++ s,o)> & {next_bytes(f,g,t,n,i,d,rv,seen,up) == None{} : Maybe<&1,Ref.Val>}:
  (ca,cb) = comma
  (ea,eb) = end
  +bytes = Wire.bytes(s)
  +pre = Domain.codes(p)
  +len = String.length(p ++ s)
  +start = Key.ready(p,s,t,n,i,Space.chars_ok(p,white),cur)
  -frame : Ref.Open = Ref.OArr{rv <> seen}
  -middle = Space.run(1n+f,g,t,n,Ref.BSep{i,frame,up},d)
  (Reject.array(p,s,o,len,vs,v,Space.chars_ok(p,white),Suffix.string_stop(s,stop),ca,ea),
    Equal.trans(Maybe<&1,Ref.Val>,next_bytes(f,g,t,n,i,d,rv,seen,up),middle,None{},Step.array_item(1n+f,g,t,n,i,d,rv,seen,up),
      Route.sep_bad(pre,bytes,f,g,t,n,i,d,frame,up,start,Space.bytes_ok(p,Space.chars_ok(p,white)),cap,
        Suffix.wire_stop(s,Suffix.string_stop(s,stop),valid),Miss.absent(s,44,{==},valid,cb),Evidence.octets(s,valid),
        Route.array_close_bad(Scan.first(bytes),U32.add(White.after(pre,i),1),rv <> seen,up,Miss.absent(s,93,{==},valid,eb)))))

def bad_result(+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,
    failed: Fail.Failure<P.Step<J.Val,J.Fr>,next_text(vs,v,s,o)> & {next_bytes(f,g,t,n,i,d,rv,seen,up) == None{} : Maybe<&1,Ref.Val>}) ->
    ArrayNext<s,o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  (text,packed) = failed
  BadArray{text,packed}

def bad(+p: String,+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,+white: Scan.Oks(~J.is_ws,Domain.codes(p)),cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(p ++ s),t,n,i),valid: Utf8.scalars(s),stop: Suffix.nonspace(s),
    comma: Copy.Dup(Punct.Missing<44,s>),end: Copy.Dup(Punct.Missing<93,s>)) -> ArrayNext<p ++ s,o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  bad_result(p ++ s,o,vs,v,f,g,t,n,i,d,rv,seen,up,
    reject(p,s,o,vs,v,f,g,t,n,i,d,rv,seen,up,white,cap,cur,valid,stop,comma,end))

def transport(+a: String,+b: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,eq: {a == b : String},h: ArrayNext<a,o,vs,v,f,g,t,n,i,d,rv,seen,up>) ->
    ArrayNext<b,o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  %eq : ArrayNext<_,o,vs,v,f,g,t,n,i,d,rv,seen,up>
  h

def source_at(+a: String,+b: String,+t: Tree.Tree<U32>,+n: U32,+i: U32,eq: {a == b : String},
    cur: Scan.Cur(Wire.bytes(a),t,n,i)) -> Scan.Cur(Wire.bytes(b),t,n,i):
  %eq : Scan.Cur(Wire.bytes(_),t,n,i)
  cur

def choose(+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(s),t,n,i),valid: Utf8.scalars(s),result: Syntax.Delimiter<93,s>) -> ArrayNext<s,o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  match result:
    case Syntax.More{+p,+r,+eq,white}:
      +src = p ++ SCon{Chr{44},r}
      transport(src,s,o,vs,v,f,g,t,n,i,d,rv,seen,up,Equal.sym(String,s,src,eq),
        more(p,r,o,vs,v,f,g,t,n,i,d,rv,seen,up,Evidence.white(p,white),cap,source_at(s,src,t,n,i,eq,cur)))
    case Syntax.EndContainer{+p,+r,+eq,white}:
      +src = p ++ SCon{Chr{93},r}
      transport(src,s,o,vs,v,f,g,t,n,i,d,rv,seen,up,Equal.sym(String,s,src,eq),
        close(p,r,o,vs,v,f,g,t,n,i,d,rv,seen,up,Evidence.white(p,white),cap,source_at(s,src,t,n,i,eq,cur)))
    case Syntax.Invalid{+p,+r,+eq,white,stop,comma,end}:
      +src = p ++ r
      +tail = Suffix.valid_tail(p,r,(%eq : Utf8.scalars(_); valid))
      transport(src,s,o,vs,v,f,g,t,n,i,d,rv,seen,up,Equal.sym(String,s,src,eq),
        bad(p,r,o,vs,v,f,g,t,n,i,d,rv,seen,up,Evidence.white(p,white),cap,source_at(s,src,t,n,i,eq,cur),tail,stop,
          Evidence.duplicate(44,r,comma),Evidence.duplicate(93,r,end)))

def array(+s: String,+o: U32,+vs: List<&2,J.Val>,+v: J.Val,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -rv: Ref.Val,-seen: List<&1,Ref.Val>,-up: List<&1,Ref.Open>,cap: N.le(U32.to_nat(n),g),
    cur: Scan.Cur(Wire.bytes(s),t,n,i),valid: Utf8.scalars(s)) -> ArrayNext<s,o,vs,v,f,g,t,n,i,d,rv,seen,up>:
  choose(s,o,vs,v,f,g,t,n,i,d,rv,seen,up,cap,cur,valid,Syntax.read(93,s))
