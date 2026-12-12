import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-packed-key-prefix-proof.bend as Key
import ./json-packed-string-trace-proof.bend as Trace
import ./json-quote-recognize-proof.bend as Read
import ./json-quote-packed-lookahead-proof.bend as Wire
import ./json-quote-packed-reject-proof.bend as Reject
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import ../encoding/utf8-spec.bend as Utf8
import bend-kit-json@0.7.3.3/json.bend as Ref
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
