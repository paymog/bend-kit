import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-packed-key-prefix-proof.bend as Key
import ./json-packed-string-trace-proof.bend as Trace
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-reject-proof.bend as Reject
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-byte-dispatch-proof.bend as Word
import ./json-packed-byte-bound-proof.bend as Bound
import ./json-packed-key-dispatch-proof.bend as Dispatch
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/value-model.bend as Model
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def bad_string(+p: List<&2,U32>,+s: String,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,34 <> Wire.bytes(s)),t,n,i),white: Scan.Oks(~Ref.is_ws,p),+cap: N.le(U32.to_nat(n),g),
    valid: Utf8.scalars(s),path: Read.BadPath<s>) ->
    {Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +xs = Wire.bytes(s)
  +wire : List<&2,U32> = 34 <> xs
  +j = White.after(p,i)
  +k = U32.add(j,1)
  -w = Ref.w.new()
  +q = Trace.skip(p,wire,t,n,i,cur)
  +inside = Scan.cur.next(34,xs,t,n,j,q)
  -a = Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d)
  -b = Space.run(1n+f,g,t,n,Ref.BKey{j,stack},d)
  -c = Space.run(f,g,t,n,Ref.BEsc{k,w,True{},stack},d)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,None{},White.key(p,wire,t,n,i,g,f,d,stack,cur,white,cap,{==}),
    Equal.trans(Maybe<&1,Ref.Val>,b,c,None{},Key.open(xs,f,g,t,n,j,d,stack,q),
      Reject.replay(1n+String.length(s),s,path,f,Nil{},g,t,n,k,w,True{},stack,d,inside,Unit{},cap,valid,N.lt_succ_self(String.length(s)))))

def failed(f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+d: U32) ->
    {Space.run(f,g,t,n,Ref.BFail{},d) == None{} : Maybe<&1,Ref.Val>}:
  match f:
    case 0n: {==}
    case 1n+left: {==}

def no_key_at(+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(xs,t,n,i),+stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},
    miss: {U32.is_eq(Scan.first(xs),34) == False{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +c = Scan.first(xs)
  -a = Tree.reify(U32,t)
  %Lead.ws.stop(g,xs,t,n,i,cur,stop) :
    {Ref.runb(f,g,Ref.level.r(d,Ref.key.r(stack,_)),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
  %Equal.sym(Array<U32> & Ref.Sb,Ref.key.b((a,c),i,stack),(a,Ref.BFail{}),
    Dispatch.key_at(c,t,i,stack,stop,miss,Word.byte(c,Bound.head(xs,octets)))) :
    {Ref.runb(f,g,Ref.level.r(d,_),n,False{},n) == None{} : Maybe<&1,Ref.Val>}
  failed(f,g,t,n,d)

def no_key(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},miss: {U32.is_eq(Scan.first(xs),34) == False{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d),Space.run(1n+f,g,t,n,Ref.BKey{j,stack},d),None{},
    White.key(p,xs,t,n,i,g,f,d,stack,cur,white,cap,stop),no_key_at(xs,f,g,t,n,j,d,stack,Trace.skip(p,xs,t,n,i,cur),stop,miss,octets))

def no_colon(+p: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -k: Bytes.Bytes,-stack: List<&1,Ref.Open>,+cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},miss: {U32.is_eq(Scan.first(xs),58) == False{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+f,g,t,n,Ref.BColon{k,i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  +c = Scan.first(xs)
  -mid = Space.run(1n+f,g,t,n,Ref.BColon{k,j,stack},d)
  -dead = Space.run(f,g,t,n,Ref.BFail{},d)
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BColon{k,i,stack},d),mid,None{},
    White.colon(p,xs,t,n,i,g,f,d,k,stack,cur,white,cap,stop),
    Equal.trans(Maybe<&1,Ref.Val>,mid,dead,None{},
      Lead.colon.step(Config.Loose{},f,g,t,n,j,xs,k,stack,d,Ref.BFail{},Trace.skip(p,xs,t,n,i,cur),stop,
        Dispatch.colon_at(c,t,j,k,stack,stop,miss,Word.byte(c,Bound.head(xs,octets)))),failed(f,g,t,n,d)))

def after_key(+pre: List<&2,U32>,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+post: List<&2,U32>,+xs: List<&2,U32>,
    +f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,pre,34 <> Trace.wire(Grammar.runs(rs),plain,List.append(&2,U32,post,xs))),t,n,i),
    before: Scan.Oks(~Ref.is_ws,pre),after: Scan.Oks(~Ref.is_ws,post),+cap: N.le(U32.to_nat(n),g),
    good: Grammar.valid(rs,plain,List.append(&2,U32,post,xs)),
    stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool},miss: {U32.is_eq(Scan.first(xs),58) == False{} : Bool},octets: Model.octets(xs)) ->
    {Space.run(1n+Trace.fuel(Grammar.runs(rs),1n+f),g,t,n,Ref.BKey{i,stack},d) == None{} : Maybe<&1,Ref.Val>}:
  +runs = Grammar.runs(rs)
  +end = List.append(&2,U32,post,xs)
  +body = Trace.wire(runs,plain,end)
  +j = White.after(pre,i)
  +k = U32.add(j,1)
  +l = Trace.advance(runs,plain,k)
  +h = Trace.fuel(runs,1n+f)
  -w = Ref.w.new()
  -name = Key.key(runs,plain)
  +lead = Trace.skip(pre,34 <> body,t,n,i,cur)
  +inside = Scan.cur.next(34,body,t,n,j,lead)
  -start = Space.run(1n+h,g,t,n,Ref.BKey{i,stack},d)
  -quote = Space.run(1n+h,g,t,n,Ref.BKey{j,stack},d)
  -escaped = Space.run(h,g,t,n,Ref.BEsc{k,w,True{},stack},d)
  -colon = Space.run(1n+f,g,t,n,Ref.BColon{name,l,stack},d)
  Equal.trans(Maybe<&1,Ref.Val>,start,quote,None{},White.key(pre,34 <> body,t,n,i,g,h,d,stack,cur,before,cap,{==}),
    Equal.trans(Maybe<&1,Ref.Val>,quote,escaped,None{},Key.open(body,h,g,t,n,j,d,stack,lead),
      Equal.trans(Maybe<&1,Ref.Val>,escaped,colon,None{},Grammar.body(rs,plain,end,t,n,g,k,w,True{},stack,d,1n+f,cap,inside,good),
        no_colon(post,xs,f,g,t,n,l,d,name,stack,Trace.finish_cursor(runs,plain,end,t,n,k,inside),after,cap,stop,miss,octets))))
