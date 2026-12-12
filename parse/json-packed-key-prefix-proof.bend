import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-container-space-proof.bend as White
import ./json-packed-escape-grammar-proof.bend as Grammar
import ./json-packed-string-trace-proof.bend as Trace
import ../json/hub/value-lead-proof.bend as Lead
import ../json/number-scan-proof.bend as Config
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def open(+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-stack: List<&1,Ref.Open>,
    cur: Scan.Cur(34 <> xs,t,n,i)) ->
    {Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d) == Space.run(f,g,t,n,Ref.BEsc{U32.add(i,1),Ref.w.new(),True{},stack},d) : Maybe<&1,Ref.Val>}:
  %Lead.ws.stop(g,34 <> xs,t,n,i,cur,{==}) :
    {Ref.runb(f,g,Ref.level.r(d,Ref.key.r(stack,_)),n,False{},n) == Space.run(f,g,t,n,Ref.BEsc{U32.add(i,1),Ref.w.new(),True{},stack},d) : Maybe<&1,Ref.Val>}
  {==}

def key(+rs: List<&2,Trace.Run>,+plain: List<&2,U32>) -> Bytes.Bytes:
  Ref.w.done(Trace.append(rs,plain,Ref.w.new()))

def colon(+p: List<&2,U32>,+tail: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,
    -k: Bytes.Bytes,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,58 <> tail),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g)) ->
    {Space.run(1n+f,g,t,n,Ref.BColon{k,i,Ref.OObj{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(p,i),1),Ref.OKey{seen,k} <> up},d) : Maybe<&1,Ref.Val>}:
  +j = White.after(p,i)
  -a : List<&1,Ref.Open> = Ref.OObj{seen} <> up
  -b : Ref.Sb = Ref.BValue{U32.add(j,1),Ref.OKey{seen,k} <> up}
  Equal.trans(Maybe<&1,Ref.Val>,Space.run(1n+f,g,t,n,Ref.BColon{k,i,a},d),Space.run(1n+f,g,t,n,Ref.BColon{k,j,a},d),Space.run(f,g,t,n,b,d),
    White.colon(p,58 <> tail,t,n,i,g,f,d,k,a,cur,white,cap,{==}),
    Lead.colon.step(Config.Loose{},f,g,t,n,j,58 <> tail,k,a,d,b,Trace.skip(p,58 <> tail,t,n,i,cur),{==},{==}))

def replay(+pre: List<&2,U32>,+rs: List<&2,Grammar.EscapeRun>,+plain: List<&2,U32>,+post: List<&2,U32>,+tail: List<&2,U32>,
    +f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-seen: List<&1,Bytes.Bytes & Ref.Val>,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,pre,34 <> Trace.wire(Grammar.runs(rs),plain,List.append(&2,U32,post,58 <> tail))),t,n,i),
    before: Scan.Oks(~Ref.is_ws,pre),after: Scan.Oks(~Ref.is_ws,post),+cap: N.le(U32.to_nat(n),g),
    good: Grammar.valid(rs,plain,List.append(&2,U32,post,58 <> tail))) ->
    {Space.run(1n+Trace.fuel(Grammar.runs(rs),1n+f),g,t,n,Ref.BKey{i,Ref.OObj{seen} <> up},d) ==
      Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(post,Trace.advance(Grammar.runs(rs),plain,U32.add(White.after(pre,i),1))),1),
        Ref.OKey{seen,key(Grammar.runs(rs),plain)} <> up},d) : Maybe<&1,Ref.Val>}:
  +runs = Grammar.runs(rs)
  +extra : List<&2,U32> = List.append(&2,U32,post,58 <> tail)
  +xs = Trace.wire(runs,plain,extra)
  +j = White.after(pre,i)
  +mid = U32.add(j,1)
  +k = Trace.advance(runs,plain,mid)
  +h = Trace.fuel(runs,1n+f)
  -a : List<&1,Ref.Open> = Ref.OObj{seen} <> up
  -name = key(runs,plain)
  +lead = Trace.skip(pre,34 <> xs,t,n,i,cur)
  +inside = Scan.cur.next(34,xs,t,n,j,lead)
  +end = Trace.finish_cursor(runs,plain,extra,t,n,mid,inside)
  -v0 = Space.run(1n+h,g,t,n,Ref.BKey{i,a},d)
  -v1 = Space.run(1n+h,g,t,n,Ref.BKey{j,a},d)
  -v2 = Space.run(h,g,t,n,Ref.BEsc{mid,Ref.w.new(),True{},a},d)
  -v3 = Space.run(1n+f,g,t,n,Ref.BColon{name,k,a},d)
  -v4 = Space.run(f,g,t,n,Ref.BValue{U32.add(White.after(post,k),1),Ref.OKey{seen,name} <> up},d)
  Equal.trans(Maybe<&1,Ref.Val>,v0,v1,v4,White.key(pre,34 <> xs,t,n,i,g,h,d,a,cur,before,cap,{==}),
    Equal.trans(Maybe<&1,Ref.Val>,v1,v2,v4,open(xs,h,g,t,n,j,d,a,lead),
      Equal.trans(Maybe<&1,Ref.Val>,v2,v3,v4,Grammar.body(rs,plain,extra,t,n,g,mid,Ref.w.new(),True{},a,d,1n+f,cap,inside,good),
        colon(post,tail,f,g,t,n,k,d,name,seen,up,end,after,cap))))
