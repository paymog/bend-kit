import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-leaf-proof.bend as Leaf
import ./json-value-miss-proof.bend as Miss
import ./json-quote-string-failure-proof.bend as Fail
import ./json-whitespace-proof.bend as Space

def S() -> Data:
  P.Step<J.Val,J.Fr>

def after_open(+p: String,+s: String,+o: U32,+n: Nat) -> P.Cur:
  Cur.after(s,Cur.at(p,SCon{Chr{123},s},o,n))

def opened(+p: String,+s: String,+o: U32,+n: Nat,+k: String,+end: P.Cur,white: Token.All(~J.is_ws,p),
    not_empty: Fail.Failure<U32,J.tok(125,after_open(p,s,o,n))>,key: {J.key(after_open(p,s,o,n)) == P.Ok{k,end} : P.Res<String>}) ->
    {J.open(P.Cur{p ++ SCon{Chr{123},s},o,n}) == P.Ok{P.Open{J.FObj{Map.new(&2,J.Val),k}},end} : P.Res<S()>}:
  Fail.Failed{at,msg,eq} = not_empty
  +r : String = SCon{Chr{123},s}
  +c : P.Cur = P.Cur{p ++ r,o,n}
  +mid = Cur.at(p,r,o,n)
  +i = P.off(mid)
  +f = P.fuel(mid)
  Cur.obj_route(c,mid,end,p,P.Open{J.FObj{Map.new(&2,J.Val),k}},i,P.quote("["),Cur.space_run(p,r,o,n,white,{==}),
    Leaf.arr_miss(123,s,i,f,{==}),Cur.object_begin(s,i,f,at,msg,k,end,eq,key))

def body_fail(+s: String,+o: U32,+n: Nat,
    close: Fail.Failure<U32,J.tok(125,P.Cur{s,U32.add(o,1),P.dec(n)})>,read: Fail.Failure<String,J.key(P.Cur{s,U32.add(o,1),P.dec(n)})>) ->
    Fail.Failure<S(),J.obj.open(P.Cur{SCon{Chr{123},s},o,n})>:
  Fail.Failed{+i,+a,e1} = close
  Fail.Failed{+j,+b,e2} = read
  +c : P.Cur = P.Cur{SCon{Chr{123},s},o,n}
  +mid : P.Cur = P.Cur{s,U32.add(o,1),P.dec(n)}
  %Equal.sym(P.Res<U32>,J.tok(125,mid),P.Err{i,a},e1) :
    Fail.Failure<S(),P.alt.r(~S(),~(d => P.map(~String,~S(),~(k => P.Open{J.FObj{Map.new(&2,J.Val),k}}),
       ~(e => P.right(~U32,~String,~(f => P.char(123,f)),~J.key,e)),d)),c,
       P.map.r(~U32,~S(),~(x => P.Leaf{J.Obj{Map.new(&2,J.Val)}}),_))>
  %Equal.sym(P.Res<String>,J.key(mid),P.Err{j,b},e2) :
    Fail.Failure<S(),P.alt.e(S(),i,a,P.map.r(~String,~S(),~(k => P.Open{J.FObj{Map.new(&2,J.Val),k}}),_))>
  Fail.alt_pick(~S(),U32.cmp(i,j),i,a,j,b)

def prefix_error(~A: Data,+i: U32,+a: String,+r: P.Res<A>,other: Fail.Failure<A,r>) -> Fail.Failure<A,P.alt.e(A,i,a,r)>:
  Fail.Failed{+j,+b,eq} = other
  %Equal.sym(P.Res<A>,r,P.Err{j,b},eq) : Fail.Failure<A,P.alt.e(A,i,a,_)>
  Fail.alt_pick(~A,U32.cmp(i,j),i,a,j,b)

def route_fail(+c: P.Cur,+d: P.Cur,+p: String,+off: U32,white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},
    arr: {J.arr.open(d) == P.Err{off,P.quote("[")} : P.Res<S()>},obj: Fail.Failure<S(),J.obj.open(d)>,
    leaf: {J.leaf(d) == P.Err{off,Space.leaf_want()} : P.Res<J.Val>}) -> Fail.Failure<S(),J.open(c)>:
  Fail.Failed{+i,+msg,eq} = obj
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
    Fail.Failure<S(),P.skip.a(~String,~S(),~(d => P.alt(~S(),~J.arr.open,
      ~(e => P.alt(~S(),~J.obj.open,~(f => P.map(~J.Val,~S(),~(v => P.Leaf{v}),~J.leaf,f)),e)),d)),_)>
  %Equal.sym(P.Res<S()>,J.arr.open(d),P.Err{off,P.quote("[")},arr) :
    Fail.Failure<S(),P.alt.r(~S(),~(e => P.alt(~S(),~J.obj.open,~(f => P.map(~J.Val,~S(),~(v => P.Leaf{v}),~J.leaf,f)),e)),d,_)>
  %Equal.sym(P.Res<S()>,J.obj.open(d),P.Err{i,msg},eq) :
    Fail.Failure<S(),P.alt.e(S(),off,P.quote("["),P.alt.r(~S(),~(f => P.map(~J.Val,~S(),~(v => P.Leaf{v}),~J.leaf,f)),d,_))>
  %Equal.sym(P.Res<J.Val>,J.leaf(d),P.Err{off,Space.leaf_want()},leaf) :
    Fail.Failure<S(),P.alt.e(S(),off,P.quote("["),P.alt.e(S(),i,msg,P.map.r(~J.Val,~S(),~(v => P.Leaf{v}),_)))>
  prefix_error(~S(),off,P.quote("["),P.alt.pick(S(),U32.cmp(i,off),i,msg,off,Space.leaf_want()),
    Fail.alt_pick(~S(),U32.cmp(i,off),i,msg,off,Space.leaf_want()))

def no_leaf(+s: String,+o: U32,+n: Nat) -> {J.leaf(P.Cur{SCon{Chr{123},s},o,n}) == P.Err{o,Space.leaf_want()} : P.Res<J.Val>}:
  +c : P.Cur = P.Cur{SCon{Chr{123},s},o,n}
  Miss.leaf_miss(c,o,Leaf.miss(110,"ull",123,s,o,n,{==}),Leaf.miss(116,"rue",123,s,o,n,{==}),Leaf.miss(102,"alse",123,s,o,n,{==}),
    Leaf.string_miss(123,s,o,n,{==}),Miss.number_miss(123,s,o,n,{==},{==},{==}))

def rejected(+p: String,+s: String,+o: U32,+n: Nat,white: Token.All(~J.is_ws,p),
    close: Fail.Failure<U32,J.tok(125,after_open(p,s,o,n))>,key: Fail.Failure<String,J.key(after_open(p,s,o,n))>) ->
    Fail.Failure<S(),J.open(P.Cur{p ++ SCon{Chr{123},s},o,n})>:
  +r : String = SCon{Chr{123},s}
  +c : P.Cur = P.Cur{p ++ r,o,n}
  +mid = Cur.at(p,r,o,n)
  +i = P.off(mid)
  +f = P.fuel(mid)
  route_fail(c,mid,p,i,Cur.space_run(p,r,o,n,white,{==}),Leaf.arr_miss(123,s,i,f,{==}),body_fail(s,i,f,close,key),no_leaf(s,i,f))
