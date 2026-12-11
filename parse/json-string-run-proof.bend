import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/list.bend as ListFacts

def plain_char(+c: U32, +tail: String, +o: U32, +n: Nat, p: {J.is_plain(c) == True{} : Bool}) ->
    {J.str.char(P.Cur{SCon{Chr{c},tail},o,n}) == P.Ok{c,P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}:
  %Equal.sym(Bool,J.is_plain(c),True{},p) :
    {P.alt.r(~U32,~(d => P.alt(~U32,~J.uchar,~J.esc.one,d)),P.Cur{SCon{Chr{c},tail},o,n},P.satisfy.if(_,c,tail,o,n,"char")) ==
      P.Ok{c,P.Cur{tail,U32.add(o,1),P.dec(n)}} : P.Res<U32>}
  {==}

def codes(s: String) -> List<&2,U32>:
  match s:
    case SNil{}: Nil{}
    case SCon{Chr{c},t}: Con{c,codes(t)}

def codes_text(s: String) -> {J.chars(codes(s)) == s : String}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      Equal.cong(String,String,x => SCon{Chr{c},x},J.chars(codes(t)),t,codes_text(t))

def gather(s: String, acc: List<&2,U32>) -> List<&2,U32>:
  match s:
    case SNil{}: acc
    case SCon{Chr{c},t}: gather(t,Con{c,acc})

def Fence(+c: P.Cur) -> Type:
  &at: U32 -> &message: String -> {P.progress(U32,P.off(c),J.str.char(c)) == P.Err{at,message} : P.Res<U32>}

def nat_cmp(n: Nat) -> {Nat.cmp(n,n) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+k: nat_cmp(k)

def merge_errors(+o: U32, +a: String, +b: String) ->
    {P.alt.e(U32,o,a,P.Err{o,b}) == P.Err{o,P.alt.join(String.eq(a,b),a,b)} : P.Res<U32>}:
  +self = Equal.trans(Cmp,U32.cmp(o,o),Nat.cmp(U32.to_nat(o),U32.to_nat(o)),EQ{},L.u32_cmp_nat(o,o),nat_cmp(U32.to_nat(o)))
  %Equal.sym(Cmp,U32.cmp(o,o),EQ{},self) :
    {P.alt.pick(U32,_,o,a,o,b) == P.Err{o,P.alt.join(String.eq(a,b),a,b)} : P.Res<U32>}
  {==}

def quote_u(+tail: String, +o: U32, +n: Nat) ->
    {J.uchar(P.Cur{SCon{Chr{34},tail},o,n}) == P.Err{o,P.quote("\\u")} : P.Res<U32>}:
  +w = P.quote("\\u")
  +same : {P.alt.e(U32,o,w,P.Err{o,w}) == P.Err{o,w} : P.Res<U32>} = merge_errors(o,w,w)
  %Equal.sym(P.Res<U32>,P.alt.e(U32,o,w,P.Err{o,w}),P.Err{o,w},same) :
    {P.alt.e(U32,o,w,P.alt.e(U32,o,w,_)) == P.Err{o,w} : P.Res<U32>}
  %Equal.sym(P.Res<U32>,P.alt.e(U32,o,w,P.Err{o,w}),P.Err{o,w},same) :
    {P.alt.e(U32,o,w,_) == P.Err{o,w} : P.Res<U32>}
  same

def quote_fence(+tail: String, +o: U32, +n: Nat) -> Fence(P.Cur{SCon{Chr{34},tail},o,n}):
  +u = P.quote("\\u")
  +a = P.quote("\\")
  +w = P.alt.join(String.eq(u,a),u,a)
  +why = P.alt.join(String.eq("char",w),"char",w)
  (o,why,
    %Equal.sym(P.Res<U32>,J.uchar(P.Cur{SCon{Chr{34},tail},o,n}),P.Err{o,u},quote_u(tail,o,n)) :
      {P.progress(U32,o,P.alt.e(U32,o,"char",P.alt.r(~U32,~J.esc.one,P.Cur{SCon{Chr{34},tail},o,n},_))) == P.Err{o,why} : P.Res<U32>}
    %Equal.sym(P.Res<U32>,P.alt.e(U32,o,u,P.Err{o,a}),P.Err{o,w},merge_errors(o,u,a)) :
      {P.progress(U32,o,P.alt.e(U32,o,"char",_)) == P.Err{o,why} : P.Res<U32>}
    %Equal.sym(P.Res<U32>,P.alt.e(U32,o,"char",P.Err{o,w}),P.Err{o,why},merge_errors(o,"char",w)) :
      {P.progress(U32,o,_) == P.Err{o,why} : P.Res<U32>}
    {==})

def steps(s: String, +off: U32) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{c,t}: {U32.is_lt(off,U32.add(off,1)) == True{} : Bool} & steps(t,U32.add(off,1))

def stop(extra: Nat, +c: P.Cur, +before: List<&2,U32>, fence: Fence(c)) ->
    {P.many.go(~U32,~J.str.char,extra,c,before,P.progress(U32,P.off(c),J.str.char(c))) ==
      P.Ok{List.reverse(&2,U32,before),c} : P.Res<List<&2,U32>>}:
  match extra:
    case 0n: {==}
    case 1n+k:
      (+at,+err,e) = fence
      %Equal.sym(P.Res<U32>,P.progress(U32,P.off(c),J.str.char(c)),P.Err{at,err},e) :
        {P.many.go(~U32,~J.str.char,1n+k,c,before,_) == P.Ok{List.reverse(&2,U32,before),c} : P.Res<List<&2,U32>>}
      {==}

def raw_head(p: String, +tail: String, +o: U32, +n: Nat, +extra: Nat, +before: List<&2,U32>,
    ready: Token.All(~J.is_plain,p), bounds: steps(p,o), fence: Fence(Token.advance(p,tail,o,n))) ->
    {P.many.go(~U32,~J.str.char,Nat.add(String.length(p),extra),P.Cur{p ++ tail,o,n},before,
      P.progress(U32,o,J.str.char(P.Cur{p ++ tail,o,n}))) ==
      P.Ok{List.reverse(&2,U32,gather(p,before)),Token.advance(p,tail,o,n)} : P.Res<List<&2,U32>>}:
  match p:
    case SNil{}:
      stop(extra,P.Cur{tail,o,n},before,fence)
    case SCon{Chr{+c},+t}:
      (ch,more) = ready
      (inc,rest) = bounds
      +new_o = U32.add(o,1)
      +new_n = P.dec(n)
      +new_c : P.Cur = P.Cur{t ++ tail,new_o,new_n}
      +fuel = Nat.add(String.length(t),extra)
      %Equal.sym(P.Res<U32>,J.str.char(P.Cur{SCon{Chr{c},t ++ tail},o,n}),P.Ok{c,new_c},plain_char(c,t ++ tail,o,n,ch)) :
        {P.many.go(~U32,~J.str.char,1n+fuel,P.Cur{SCon{Chr{c},t ++ tail},o,n},before,P.progress(U32,o,_)) ==
          P.Ok{List.reverse(&2,U32,gather(t,Con{c,before})),Token.advance(t,tail,new_o,new_n)} : P.Res<List<&2,U32>>}
      %Equal.sym(Bool,U32.is_lt(o,new_o),True{},inc) :
        {P.many.go(~U32,~J.str.char,1n+fuel,P.Cur{SCon{Chr{c},t ++ tail},o,n},before,
          P.progress.if(U32,_,c,new_c,new_o)) == P.Ok{List.reverse(&2,U32,gather(t,Con{c,before})),Token.advance(t,tail,new_o,new_n)} : P.Res<List<&2,U32>>}
      raw_head(t,tail,new_o,new_n,extra,Con{c,before},more,rest,fence)

def fence_at(p: String, +tail: String, +o: U32, +n: Nat) ->
    Fence(Token.advance(p,SCon{Chr{34},tail},o,n)):
  match p:
    case SNil{}: quote_fence(tail,o,n)
    case SCon{c,t}: fence_at(t,tail,U32.add(o,1),P.dec(n))

def close_at(p: String, +tail: String, +o: U32, +n: Nat) ->
    {P.char(34,Token.advance(p,SCon{Chr{34},tail},o,n)) ==
      P.Ok{34,Token.advance(p ++ "\"",tail,o,n)} : P.Res<U32>}:
  match p:
    case SNil{}: {==}
    case SCon{c,t}: close_at(t,tail,U32.add(o,1),P.dec(n))

def gather_list(s: String, +acc: List<&2,U32>) ->
    {gather(s,acc) == List.reverse.go(&2,U32,codes(s),acc) : List<&2,U32>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{c},t}: gather_list(t,Con{c,acc})

def raw_plain(+p: String, +tail: String, +o: U32, +extra: Nat,
    ready: Token.All(~J.is_plain,p), bounds: steps(p,o)) ->
    {P.many(~U32,~J.str.char,P.Cur{p ++ SCon{Chr{34},tail},o,Nat.add(String.length(p),extra)}) ==
      P.Ok{codes(p),Token.advance(p,SCon{Chr{34},tail},o,Nat.add(String.length(p),extra))} : P.Res<List<&2,U32>>}:
  +n = Nat.add(String.length(p),extra)
  +r : String = SCon{Chr{34},tail}
  +end = Token.advance(p,r,o,n)
  %ListFacts.reverse_reverse(&2,U32,codes(p)) :
    {P.many(~U32,~J.str.char,P.Cur{p ++ r,o,n}) == P.Ok{_,end} : P.Res<List<&2,U32>>}
  %gather_list(p,Nil{}) :
    {P.many(~U32,~J.str.char,P.Cur{p ++ r,o,n}) == P.Ok{List.reverse(&2,U32,_),end} : P.Res<List<&2,U32>>}
  raw_head(p,r,o,n,extra,Nil{},ready,bounds,fence_at(p,tail,o,n))
