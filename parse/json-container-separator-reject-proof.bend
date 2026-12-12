import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-container-proof.bend as Cur
import ./json-token-proof.bend as Token
import ./json-container-punctuation-proof.bend as Punct
import ./json-quote-string-failure-proof.bend as Fail

def cast_array(+xs: List<&2,J.Val>,+v: J.Val,+r: P.Res<U32>,fail: Fail.Failure<U32,r>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.arr.next(v <> xs,r)>:
  Fail.Failed{+i,+a,eq} = fail
  Fail.Failed{i,a,Equal.cong(P.Res<U32>,P.Res<P.Step<J.Val,J.Fr>>,z => J.arr.next(v <> xs,z),r,P.Err{i,a},eq)}

def array_fail(+c: P.Cur,+d: P.Cur,+p: String,+xs: List<&2,J.Val>,+v: J.Val,
    white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},comma: Fail.Failure<U32,P.char(44,d)>,close: Fail.Failure<U32,P.char(93,d)>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FArr{xs},v,c)>:
  Fail.Failed{+i,+a,e1} = comma
  Fail.Failed{+j,+b,e2} = close
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.arr.next(v <> xs,P.skip.a(~String,~U32,~(d => P.alt(~U32,~(e => P.char(44,e)),~(e => P.char(93,e)),d)),_))>
  %Equal.sym(P.Res<U32>,P.char(44,d),P.Err{i,a},e1) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.arr.next(v <> xs,P.alt.r(~U32,~(e => P.char(93,e)),d,_))>
  %Equal.sym(P.Res<U32>,P.char(93,d),P.Err{j,b},e2) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.arr.next(v <> xs,P.alt.e(U32,i,a,_))>
  cast_array(xs,v,P.alt.pick(U32,U32.cmp(i,j),i,a,j,b),Fail.alt_pick(~U32,U32.cmp(i,j),i,a,j,b))

def array(+p: String,+s: String,+o: U32,+n: Nat,+xs: List<&2,J.Val>,+v: J.Val,
    white: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,s),comma: Punct.Missing<44,s>,close: Punct.Missing<93,s>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FArr{xs},v,P.Cur{p ++ s,o,n})>:
  +c : P.Cur = P.Cur{p ++ s,o,n}
  +d = Cur.at(p,s,o,n)
  +a = P.off(d)
  +b = P.fuel(d)
  +ws = Cur.space_run(p,s,o,n,white,stop)
  array_fail(c,d,p,xs,v,ws,Punct.absent(44,s,a,b,comma),Punct.absent(93,s,a,b,close))

def cast_object(+m: Map<&2,J.Val>,+r: P.Res<Maybe<&2,String>>,fail: Fail.Failure<Maybe<&2,String>,r>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(m,r)>:
  Fail.Failed{+i,+a,eq} = fail
  Fail.Failed{i,a,Equal.cong(P.Res<Maybe<&2,String>>,P.Res<P.Step<J.Val,J.Fr>>,z => J.obj.next(m,z),r,P.Err{i,a},eq)}

def object_fail(+c: P.Cur,+d: P.Cur,+p: String,+m: Map<&2,J.Val>,+k: String,+v: J.Val,
    white: {J.ws(c) == P.Ok{p,d} : P.Res<String>},comma: Fail.Failure<U32,P.char(44,d)>,close: Fail.Failure<U32,P.char(125,d)>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,c)>:
  Fail.Failed{+i,+a,e1} = comma
  Fail.Failed{+j,+b,e2} = close
  +u = Map.set(&2,J.Val,m,k,v)
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(u,P.skip.a(~String,~Maybe<&2,String>,~(d => P.alt(~Maybe<&2,String>,
      ~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d)),_))>
  %Equal.sym(P.Res<U32>,P.char(44,d),P.Err{i,a},e1) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(u,P.alt.r(~Maybe<&2,String>,
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d,
      P.map.r(~String,~Maybe<&2,String>,~(k => Some{k}),P.skip.a(~U32,~String,~J.key,_))))>
  %Equal.sym(P.Res<U32>,P.char(125,d),P.Err{j,b},e2) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(u,P.alt.e(Maybe<&2,String>,i,a,P.map.r(~U32,~Maybe<&2,String>,~(x => None{}),_)))>
  cast_object(u,P.alt.pick(Maybe<&2,String>,U32.cmp(i,j),i,a,j,b),Fail.alt_pick(~Maybe<&2,String>,U32.cmp(i,j),i,a,j,b))

def object(+p: String,+s: String,+o: U32,+n: Nat,+m: Map<&2,J.Val>,+k: String,+v: J.Val,
    white: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,s),comma: Punct.Missing<44,s>,close: Punct.Missing<125,s>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,P.Cur{p ++ s,o,n})>:
  +c : P.Cur = P.Cur{p ++ s,o,n}
  +d = Cur.at(p,s,o,n)
  +a = P.off(d)
  +b = P.fuel(d)
  object_fail(c,d,p,m,k,v,Cur.space_run(p,s,o,n,white,stop),Punct.absent(44,s,a,b,comma),Punct.absent(125,s,a,b,close))

def bad_key_at(+c: P.Cur,+p: String,+s: String,+o: U32,+n: Nat,+m: Map<&2,J.Val>,+k: String,+v: J.Val,
    white: {J.ws(c) == P.Ok{p,P.Cur{SCon{Chr{44},s},o,n}} : P.Res<String>},
    key: Fail.Failure<String,J.key(P.Cur{s,U32.add(o,1),P.dec(n)})>) ->
    Fail.Failure<P.Step<J.Val,J.Fr>,J.next(J.FObj{m,k},v,c)>:
  Fail.Failed{+i,+a,eq} = key
  +d : P.Cur = P.Cur{SCon{Chr{44},s},o,n}
  +e : P.Cur = P.Cur{s,U32.add(o,1),P.dec(n)}
  +b = P.quote(SCon{Chr{125},SNil{}})
  +u = Map.set(&2,J.Val,m,k,v)
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{p,d},white) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(u,P.skip.a(~String,~Maybe<&2,String>,~(d => P.alt(~Maybe<&2,String>,
      ~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d)),_))>
  %Equal.sym(P.Res<String>,J.key(e),P.Err{i,a},eq) :
    Fail.Failure<P.Step<J.Val,J.Fr>,J.obj.next(u,P.alt.r(~Maybe<&2,String>,
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d,
      P.map.r(~String,~Maybe<&2,String>,~(k => Some{k}),_)))>
  cast_object(u,P.alt.pick(Maybe<&2,String>,U32.cmp(i,o),i,a,o,b),Fail.alt_pick(~Maybe<&2,String>,U32.cmp(i,o),i,a,o,b))
