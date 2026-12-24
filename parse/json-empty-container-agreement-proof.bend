import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-leaf-proof.bend as Leaf
import ./json-whitespace-proof.bend as Space
import ./json-packed-string-trace-proof.bend as Trace
import ./json-packed-container-space-proof.bend as White
import ./json-packed-container-open-proof.bend as Open
import ./json-packed-container-step-proof.bend as Step
import ../json/scan-proof.bend as Scan
import ../lemmas/array.bend as Tree
import bend-kit-json@0.7.3.3/json.bend as Ref
import bend-mathlib@0.8.0.0/nat.bend as N

def lit(+h: U32,+s: String) -> String:
  SCon{Chr{h},s}

def text_end(+bracket: U32,+close: U32,+p: String,+q: String,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  +r = lit(close,tail)
  +mid = Cur.at(p,lit(bracket,q ++ r),o,n)
  +d = Cur.after(q ++ r,mid)
  Cur.after(tail,Cur.at(q,r,P.off(d),P.fuel(d)))

def string_array(+p: String,+q: String,+s: String,+o: U32,+n: Nat,before: Token.All(~J.is_ws,p),after: Token.All(~J.is_ws,q)) ->
    {J.open(P.Cur{p ++ lit(91,q ++ lit(93,s)),o,n}) == P.Ok{P.Leaf{J.Arr{Nil{}}},text_end(91,93,p,q,s,o,n)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +r = lit(91,q ++ lit(93,s))
  +c : P.Cur = P.Cur{p ++ r,o,n}
  +mid = Cur.at(p,r,o,n)
  Cur.arr_route(c,mid,text_end(91,93,p,q,s,o,n),p,P.Leaf{J.Arr{Nil{}}},Cur.space_run(p,r,o,n,before,{==}),
    Cur.array_empty(q,s,P.off(mid),P.fuel(mid),after))

def string_object(+p: String,+q: String,+s: String,+o: U32,+n: Nat,before: Token.All(~J.is_ws,p),after: Token.All(~J.is_ws,q)) ->
    {J.open(P.Cur{p ++ lit(123,q ++ lit(125,s)),o,n}) == P.Ok{P.Leaf{J.Obj{Map.new(&2,J.Val)}},text_end(123,125,p,q,s,o,n)} : P.Res<P.Step<J.Val,J.Fr>>}:
  +body = q ++ lit(125,s)
  +r = lit(123,body)
  +c : P.Cur = P.Cur{p ++ r,o,n}
  +mid = Cur.at(p,r,o,n)
  +i = P.off(mid)
  +left = P.fuel(mid)
  Cur.obj_route(c,mid,text_end(123,125,p,q,s,o,n),p,P.Leaf{J.Obj{Map.new(&2,J.Val)}},i,P.quote("["),Cur.space_run(p,r,o,n,before,{==}),
    Leaf.arr_miss(123,body,i,left,{==}),Cur.object_empty(q,s,i,left,after))

def byte_end(+p: List<&2,U32>,+q: List<&2,U32>,+i: U32) -> U32:
  U32.add(White.after(q,U32.add(White.after(p,i),1)),1)

def packed_array(+p: List<&2,U32>,+q: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,91 <> List.append(&2,U32,q,93 <> xs)),t,n,i),before: Scan.Oks(~Ref.is_ws,p),after: Scan.Oks(~Ref.is_ws,q),
    +cap: N.le(U32.to_nat(n),g),room: {U32.is_lt(d,n) == True{} : Bool}) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{Nil{}},byte_end(p,q,i),up},d) : Maybe<&1,Ref.Val>}:
  +wire = List.append(&2,U32,q,93 <> xs)
  +j = White.after(p,i)
  +k = U32.add(j,1)
  +end = White.after(q,k)
  +inside = Scan.cur.next(91,wire,t,n,j,Trace.skip(p,91 <> wire,t,n,i,cur))
  -arr : Ref.Open = Ref.OArr{Nil{}}
  -a = Space.run(2n+f,g,t,n,Ref.BValue{i,up},d)
  -b = Space.run(1n+f,g,t,n,Ref.BFirst{k,arr,up},d)
  -c = Space.run(1n+f,g,t,n,Ref.BFirst{end,arr,up},d)
  -z = Space.run(f,g,t,n,Ref.BAfter{Ref.Arr{Nil{}},byte_end(p,q,i),up},d)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,z,Open.array(p,wire,1n+f,g,t,n,i,d,up,cur,before,cap),
    Equal.trans(Maybe<&1,Ref.Val>,b,c,z,White.first(q,93 <> xs,t,n,k,g,f,d,arr,up,inside,after,cap,{==}),
      Step.empty_array(xs,f,g,t,n,end,d,up,room,Trace.skip(q,93 <> xs,t,n,k,inside))))

def packed_object(+p: List<&2,U32>,+q: List<&2,U32>,+xs: List<&2,U32>,+f: Nat,+g: Nat,+t: Tree.Tree<U32>,+n: U32,+i: U32,+d: U32,-up: List<&1,Ref.Open>,
    +cur: Scan.Cur(List.append(&2,U32,p,123 <> List.append(&2,U32,q,125 <> xs)),t,n,i),before: Scan.Oks(~Ref.is_ws,p),after: Scan.Oks(~Ref.is_ws,q),
    +cap: N.le(U32.to_nat(n),g),room: {U32.is_lt(d,n) == True{} : Bool}) ->
    {Space.run(2n+f,g,t,n,Ref.BValue{i,up},d) == Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{Nil{}},byte_end(p,q,i),up},d) : Maybe<&1,Ref.Val>}:
  +wire = List.append(&2,U32,q,125 <> xs)
  +j = White.after(p,i)
  +k = U32.add(j,1)
  +end = White.after(q,k)
  +inside = Scan.cur.next(123,wire,t,n,j,Trace.skip(p,123 <> wire,t,n,i,cur))
  -obj : Ref.Open = Ref.OObj{Nil{}}
  -a = Space.run(2n+f,g,t,n,Ref.BValue{i,up},d)
  -b = Space.run(1n+f,g,t,n,Ref.BFirst{k,obj,up},d)
  -c = Space.run(1n+f,g,t,n,Ref.BFirst{end,obj,up},d)
  -z = Space.run(f,g,t,n,Ref.BAfter{Ref.Obj{Nil{}},byte_end(p,q,i),up},d)
  Equal.trans(Maybe<&1,Ref.Val>,a,b,z,Open.object(p,wire,1n+f,g,t,n,i,d,up,cur,before,cap),
    Equal.trans(Maybe<&1,Ref.Val>,b,c,z,White.first(q,125 <> xs,t,n,k,g,f,d,obj,up,inside,after,cap,{==}),
      Step.empty_object(xs,f,g,t,n,end,d,up,room,Trace.skip(q,125 <> xs,t,n,k,inside))))
