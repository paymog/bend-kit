import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token

def spaced(~A: Data,~p: P.Cur -> P.Res<A>,+c: P.Cur,+mid: P.Cur,+s: String,r: {J.ws(c) == P.Ok{s,mid} : P.Res<String>}) ->
    {P.right(~String,~A,~J.ws,~p,c) == p(mid) : P.Res<A>}:
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{s,mid},r) : {P.skip.a(~String,~A,~p,_) == p(mid) : P.Res<A>}
  {==}

def at(+p: String,+tail: String,+o: U32,+n: Nat) -> P.Cur:
  +r = Token.advance(p,tail,o,n)
  P.Cur{tail,P.off(r),P.fuel(r)}

def at_exact(p: String,+tail: String,+o: U32,+n: Nat) ->
    {Token.advance(p,tail,o,n) == at(p,tail,o,n) : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{x,t}: at_exact(t,tail,U32.add(o,1),P.dec(n))

def space_run(+p: String,+tail: String,+o: U32,+n: Nat,h: Token.All(~J.is_ws,p),stop: Token.Stopped(~J.is_ws,tail)) ->
    {J.ws(P.Cur{p ++ tail,o,n}) == P.Ok{p,at(p,tail,o,n)} : P.Res<String>}:
  %at_exact(p,tail,o,n) : {J.ws(P.Cur{p ++ tail,o,n}) == P.Ok{p,_} : P.Res<String>}
  Token.scan(~J.is_ws,p,tail,o,n,h,stop)

def after(s: String,+c: P.Cur) -> P.Cur:
  P.Cur{s,U32.add(P.off(c),1),P.dec(P.fuel(c))}

def arr_more(+xs: List<&2,J.Val>,+v: J.Val,+p: String,+s: String,+o: U32,+n: Nat,h: Token.All(~J.is_ws,p)) ->
    {J.next(J.FArr{xs},v,P.Cur{p ++ SCon{Chr{44},s},o,n}) ==
      P.Ok{P.Open{J.FArr{Con{v,xs}}},after(s,at(p,SCon{Chr{44},s},o,n))} : P.Res<P.Step<J.Val,J.Fr>>}:
  +tail : String = SCon{Chr{44},s}
  +mid = at(p,tail,o,n)
  +end = after(s,mid)
  +r = spaced(~U32,~(d => P.alt(~U32,~(e => P.char(44,e)),~(e => P.char(93,e)),d)),
    P.Cur{p ++ tail,o,n},mid,p,space_run(p,tail,o,n,h,{==}))
  %Equal.sym(P.Res<U32>,J.arr.sep(P.Cur{p ++ tail,o,n}),P.Ok{44,end},r) :
    {J.arr.next(Con{v,xs},_) == P.Ok{P.Open{J.FArr{Con{v,xs}}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def arr_close(+xs: List<&2,J.Val>,+v: J.Val,+p: String,+s: String,+o: U32,+n: Nat,h: Token.All(~J.is_ws,p)) ->
    {J.next(J.FArr{xs},v,P.Cur{p ++ SCon{Chr{93},s},o,n}) ==
      P.Ok{P.Leaf{J.Arr{List.reverse(&2,J.Val,Con{v,xs})}},after(s,at(p,SCon{Chr{93},s},o,n))} : P.Res<P.Step<J.Val,J.Fr>>}:
  +tail : String = SCon{Chr{93},s}
  +mid = at(p,tail,o,n)
  +end = after(s,mid)
  +r = spaced(~U32,~(d => P.alt(~U32,~(e => P.char(44,e)),~(e => P.char(93,e)),d)),
    P.Cur{p ++ tail,o,n},mid,p,space_run(p,tail,o,n,h,{==}))
  %Equal.sym(P.Res<U32>,J.arr.sep(P.Cur{p ++ tail,o,n}),P.Ok{93,end},r) :
    {J.arr.next(Con{v,xs},_) == P.Ok{P.Leaf{J.Arr{List.reverse(&2,J.Val,Con{v,xs})}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def obj_close(+m: Map<&2,J.Val>,+k: String,+v: J.Val,+p: String,+s: String,+o: U32,+n: Nat,h: Token.All(~J.is_ws,p)) ->
    {J.next(J.FObj{m,k},v,P.Cur{p ++ SCon{Chr{125},s},o,n}) ==
      P.Ok{P.Leaf{J.Obj{Map.set(&2,J.Val,m,k,v)}},after(s,at(p,SCon{Chr{125},s},o,n))} : P.Res<P.Step<J.Val,J.Fr>>}:
  +tail : String = SCon{Chr{125},s}
  +mid = at(p,tail,o,n)
  +end = after(s,mid)
  +r = spaced(~Maybe<&2,String>,~(d => P.alt(~Maybe<&2,String>,~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),
      ~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d)),
    P.Cur{p ++ tail,o,n},mid,p,space_run(p,tail,o,n,h,{==}))
  %Equal.sym(P.Res<Maybe<&2,String>>,J.obj.sep(P.Cur{p ++ tail,o,n}),P.Ok{None{},end},r) :
    {J.obj.next(Map.set(&2,J.Val,m,k,v),_) == P.Ok{P.Leaf{J.Obj{Map.set(&2,J.Val,m,k,v)}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def key_end(+c: P.Cur,+mid: P.Cur,+d: P.Cur,+end: P.Cur,+spaces: String,+k: String,
    skipped: {J.ws(c) == P.Ok{spaces,mid} : P.Res<String>},read: {J.str(mid) == P.Ok{k,d} : P.Res<String>},
    colon: {J.tok(58,d) == P.Ok{58,end} : P.Res<U32>}) ->
    {J.key(c) == P.Ok{k,end} : P.Res<String>}:
  %Equal.sym(P.Res<String>,J.ws(c),P.Ok{spaces,mid},skipped) :
    {P.skip.a(~String,~String,~(d => P.left(~String,~U32,~J.str,~(e => J.tok(58,e)),d)),_) == P.Ok{k,end} : P.Res<String>}
  %Equal.sym(P.Res<String>,J.str(mid),P.Ok{k,d},read) :
    {P.keep.a(~String,~U32,~(e => J.tok(58,e)),_) == P.Ok{k,end} : P.Res<String>}
  Equal.cong(P.Res<U32>,P.Res<String>,r => P.keep.b(String,U32,k,r),J.tok(58,d),P.Ok{58,end},colon)

def obj_more_sep(+s: String,+o: U32,+n: Nat,+other: String,+end: P.Cur,
    key: {J.key(P.Cur{s,U32.add(o,1),P.dec(n)}) == P.Ok{other,end} : P.Res<String>}) ->
    {P.alt(~Maybe<&2,String>,~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),
      ~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),P.Cur{SCon{Chr{44},s},o,n}) ==
      P.Ok{Some{other},end} : P.Res<Maybe<&2,String>>}:
  %Equal.sym(P.Res<String>,J.key(P.Cur{s,U32.add(o,1),P.dec(n)}),P.Ok{other,end},key) :
    {P.alt.r(~Maybe<&2,String>,~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),
      P.Cur{SCon{Chr{44},s},o,n},P.map.r(~String,~Maybe<&2,String>,~(k => Some{k}),_)) ==
      P.Ok{Some{other},end} : P.Res<Maybe<&2,String>>}
  {==}

def obj_more(+m: Map<&2,J.Val>,+k: String,+v: J.Val,+p: String,+s: String,+o: U32,+n: Nat,+other: String,+end: P.Cur,
    h: Token.All(~J.is_ws,p),key: {J.key(after(s,at(p,SCon{Chr{44},s},o,n))) == P.Ok{other,end} : P.Res<String>}) ->
    {J.next(J.FObj{m,k},v,P.Cur{p ++ SCon{Chr{44},s},o,n}) ==
      P.Ok{P.Open{J.FObj{Map.set(&2,J.Val,m,k,v),other}},end} : P.Res<P.Step<J.Val,J.Fr>>}:
  +tail : String = SCon{Chr{44},s}
  +mid = at(p,tail,o,n)
  +start : P.Cur = P.Cur{p ++ tail,o,n}
  +q = spaced(~Maybe<&2,String>,~(d => P.alt(~Maybe<&2,String>,~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),
      ~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
      ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),d)),
    start,mid,p,space_run(p,tail,o,n,h,{==}))
  %Equal.sym(P.Res<Maybe<&2,String>>,J.obj.sep(start),P.Ok{Some{other},end},
    Equal.trans(P.Res<Maybe<&2,String>>,J.obj.sep(start),
      P.alt(~Maybe<&2,String>,~(e => P.map(~String,~Maybe<&2,String>,~(k => Some{k}),
        ~(f => P.right(~U32,~String,~(g => P.char(44,g)),~J.key,f)),e)),
        ~(e => P.map(~U32,~Maybe<&2,String>,~(x => None{}),~(f => P.char(125,f)),e)),mid),
      P.Ok{Some{other},end},q,obj_more_sep(s,P.off(mid),P.fuel(mid),other,end,key))) :
    {J.obj.next(Map.set(&2,J.Val,m,k,v),_) == P.Ok{P.Open{J.FObj{Map.set(&2,J.Val,m,k,v),other}},end} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}
