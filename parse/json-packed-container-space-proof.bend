import Base
import ./json-whitespace-proof.bend as Space
import ./json-packed-string-trace-proof.bend as Trace
import ../json/scan-proof.bend as Scan
import ../json/hub/scan-proof.bend as Read
import ../json/string-scan-proof.bend as Span
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N

def after(+p: List<&2,U32>,+i: U32) -> U32:
  U32.add(i,U32.from_nat(Scan.len(p)))

def scan(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,
    +cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),
    +stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i) == Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,after(p,i)) : Array<U32> & U32 & U32}:
  +j = after(p,i)
  +d = Trace.skip(p,xs,t,n,i,cur)
  -a = Tree.reify(U32,t)
  -mid : Array<U32> & U32 & U32 = (a,j,Scan.first(xs))
  Equal.trans(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,a,n,i),mid,Ref.run(~Ref.is_ws,g,a,n,j),
    Read.run.walk(~Ref.is_ws,p,g,xs,t,n,i,j,cur,white,Span.room.of(p,xs,t,n,i,g,cap,cur),stop,Scan.cur.len(xs,t,n,j,d)),
    Equal.sym(Array<U32> & U32 & U32,Ref.run(~Ref.is_ws,g,a,n,j),mid,Read.run.stop(~Ref.is_ws,g,xs,t,n,j,d,stop)))

def first(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,+f: Nat,+d: U32,
    -open: Ref.Open,-stack: List<&1,Ref.Open>,cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),
    white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BFirst{i,open,stack},d) == Space.run(1n+f,g,t,n,Ref.BFirst{after(p,i),open,stack},d) : Maybe<&1,Ref.Val>}:
  Equal.cong(Array<U32> & U32 & U32,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.first.limit(n,d,open,stack,r),n,False{},n),
    Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,after(p,i)),scan(p,xs,t,n,i,g,cur,white,cap,stop))

def separator(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,+f: Nat,+d: U32,
    -open: Ref.Open,-stack: List<&1,Ref.Open>,cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),
    white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BSep{i,open,stack},d) == Space.run(1n+f,g,t,n,Ref.BSep{after(p,i),open,stack},d) : Maybe<&1,Ref.Val>}:
  Equal.cong(Array<U32> & U32 & U32,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.sep.r(d,open,stack,r),n,False{},n),
    Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,after(p,i)),scan(p,xs,t,n,i,g,cur,white,cap,stop))

def key(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,+f: Nat,+d: U32,
    -stack: List<&1,Ref.Open>,cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),
    white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BKey{i,stack},d) == Space.run(1n+f,g,t,n,Ref.BKey{after(p,i),stack},d) : Maybe<&1,Ref.Val>}:
  Equal.cong(Array<U32> & U32 & U32,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.level.r(d,Ref.key.r(stack,r)),n,False{},n),
    Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,after(p,i)),scan(p,xs,t,n,i,g,cur,white,cap,stop))

def colon(+p: List<&2,U32>,+xs: List<&2,U32>,+t: Tree.Tree<U32>,+n: U32,+i: U32,+g: Nat,+f: Nat,+d: U32,
    -k: Bytes.Bytes,-stack: List<&1,Ref.Open>,cur: Scan.Cur(List.append(&2,U32,p,xs),t,n,i),
    white: Scan.Oks(~Ref.is_ws,p),cap: N.le(U32.to_nat(n),g),stop: {Ref.is_ws(Scan.first(xs)) == False{} : Bool}) ->
    {Space.run(1n+f,g,t,n,Ref.BColon{k,i,stack},d) == Space.run(1n+f,g,t,n,Ref.BColon{k,after(p,i),stack},d) : Maybe<&1,Ref.Val>}:
  Equal.cong(Array<U32> & U32 & U32,Maybe<&1,Ref.Val>,r => Ref.runb(f,g,Ref.level.r(d,Ref.colon.r(k,stack,r)),n,False{},n),
    Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,i),Ref.run(~Ref.is_ws,g,Tree.reify(U32,t),n,after(p,i)),scan(p,xs,t,n,i,g,cur,white,cap,stop))
