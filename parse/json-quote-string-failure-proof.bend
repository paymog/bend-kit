import Base
import ./parse.bend as P
import ./json.bend as J

type Failure<-A: Data,-r: P.Res<A>> is Data:
  Failed{at: U32,message: String,form: {r == P.Err{at,message} : P.Res<A>}}

def alt_pick(~A: Data,b: Cmp,+i: U32,+x: String,+j: U32,+y: String) -> Failure<A,P.alt.pick(A,b,i,x,j,y)>:
  match b:
    case LT{}: Failed{j,y,{==}}
    case GT{}: Failed{i,x,{==}}
    case EQ{}: Failed{i,P.alt.join(String.eq(x,y),x,y),{==}}

def alt(~A: Data,~p: P.Cur -> P.Res<A>,~q: P.Cur -> P.Res<A>,+c: P.Cur,first: Failure<A,p(c)>,second: Failure<A,q(c)>) ->
    Failure<A,P.alt(~A,~p,~q,c)>:
  Failed{+i,+x,ei} = first
  Failed{+j,+y,ej} = second
  %Equal.sym(P.Res<A>,p(c),P.Err{i,x},ei) : Failure<A,P.alt.r(~A,~q,c,_)>
  %Equal.sym(P.Res<A>,q(c),P.Err{j,y},ej) : Failure<A,P.alt.e(A,i,x,_)>
  alt_pick(~A,U32.cmp(i,j),i,x,j,y)

def mapped(~A: Data,~B: Data,~f: A -> B,+r: P.Res<A>,proof: Failure<A,r>) -> Failure<B,P.map.r(~A,~B,~f,r)>:
  Failed{+at,+why,form} = proof
  %Equal.sym(P.Res<A>,r,P.Err{at,why},form) : Failure<B,P.map.r(~A,~B,~f,_)>
  Failed{at,why,{==}}

def bound(~A: Data,~B: Data,~k: A -> P.Cur -> P.Res<B>,+r: P.Res<A>,proof: Failure<A,r>) -> Failure<B,P.bind.r(~A,~B,~k,r)>:
  Failed{+at,+why,form} = proof
  %Equal.sym(P.Res<A>,r,P.Err{at,why},form) : Failure<B,P.bind.r(~A,~B,~k,_)>
  Failed{at,why,{==}}

def seq_start(~A: Data,~B: Data,~q: P.Cur -> P.Res<B>,+r: P.Res<A>,proof: Failure<A,r>) -> Failure<P.Both(A,B),P.seq.a(~A,~B,~q,r)>:
  Failed{+at,+why,form} = proof
  %Equal.sym(P.Res<A>,r,P.Err{at,why},form) : Failure<P.Both(A,B),P.seq.a(~A,~B,~q,_)>
  Failed{at,why,{==}}

def skip_start(~A: Data,~B: Data,~q: P.Cur -> P.Res<B>,+r: P.Res<A>,proof: Failure<A,r>) -> Failure<B,P.skip.a(~A,~B,~q,r)>:
  Failed{+at,+why,form} = proof
  %Equal.sym(P.Res<A>,r,P.Err{at,why},form) : Failure<B,P.skip.a(~A,~B,~q,_)>
  Failed{at,why,{==}}

def syntax_u(+c: P.Cur,+none: Failure<U32,J.esc.u(c)>) -> Failure<U32,J.uchar(c)>:
  +u = J.esc.u(c)
  +hi = J.u.hi(c)
  +lo = J.u.lo(c)
  +hf : Failure<U32,hi> = bound(~U32,~U32,~(v => d => J.hi.k(v,d)),u,none)
  +lf : Failure<U32,lo> = bound(~U32,~U32,~(v => d => J.lo.k(v,d)),u,none)
  +joined = P.seq(~U32,~U32,~J.u.hi,~J.u.lo,c)
  +no_pair : Failure<U32,P.map.r(~P.Both(U32,U32),~U32,~J.join,joined)> =
    mapped(~P.Both(U32,U32),~U32,~J.join,joined,seq_start(~U32,~U32,~J.u.lo,hi,hf))
  +no_high = mapped(~U32,~U32,~(v => 65533),hi,hf)
  +no_low = mapped(~U32,~U32,~(v => 65533),lo,lf)
  +no_inner = alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,c,no_low,none)
  +no_outer = alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
    ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),c,no_high,no_inner)
  alt(~U32,~(d => P.map(~P.Both(U32,U32),~U32,~J.join,~(e => P.seq(~U32,~U32,~J.u.hi,~J.u.lo,e)),d)),
    ~(d => P.alt(~U32,~(e => P.map(~U32,~U32,~(v => 65533),~J.u.hi,e)),
      ~(e => P.alt(~U32,~(f => P.map(~U32,~U32,~(v => 65533),~J.u.lo,f)),~J.esc.u,e)),d)),c,no_pair,no_outer)

def char_fail(+t: String,+o: U32,+n: Nat,unicode: Failure<U32,J.uchar(P.Cur{SCon{Chr{92},t},o,n})>,
    short: Failure<U32,J.esc.one(P.Cur{SCon{Chr{92},t},o,n})>) ->
    Failure<U32,J.str.char(P.Cur{SCon{Chr{92},t},o,n})>:
  +c : P.Cur = P.Cur{SCon{Chr{92},t},o,n}
  alt(~U32,~(d => P.satisfy(~J.is_plain,"char",d)),~(d => P.alt(~U32,~J.uchar,~J.esc.one,d)),c,Failed{o,"char",{==}},
    alt(~U32,~J.uchar,~J.esc.one,c,unicode,short))

def prefix_miss(+s: String,+o: U32,+n: Nat,no: {String.starts_with(s,"\\u") == False{} : Bool}) -> Failure<U32,J.esc.u(P.Cur{s,o,n})>:
  %Equal.sym(Bool,String.starts_with(s,"\\u"),False{},no) : Failure<U32,P.skip.a(~String,~U32,~J.hex4,P.lit.if(_,"\\u",s,o,n))>
  Failed{o,P.quote("\\u"),{==}}

def no_char(+c: U32,+tail: String,+o: U32,+n: Nat,+w: U32,h: {U32.is_eq(c,w) == False{} : Bool}) ->
    Failure<U32,P.char(w,P.Cur{SCon{Chr{c},tail},o,n})>:
  +name = P.quote(SCon{Chr{w},SNil{}})
  %Equal.sym(Bool,U32.is_eq(c,w),False{},h) : Failure<U32,P.satisfy.if(_,c,tail,o,n,name)>
  Failed{o,name,{==}}

def raw(+c: U32,+tail: String,+o: U32,+n: Nat,+slash: {U32.is_eq(c,92) == False{} : Bool},plain: {J.is_plain(c) == False{} : Bool}) ->
    Failure<U32,J.str.char(P.Cur{SCon{Chr{c},tail},o,n})>:
  %Equal.sym(Bool,J.is_plain(c),False{},plain) : Failure<U32,J.str.read(_,U32.is_eq(c,92),c,tail,o,n)>
  %Equal.sym(Bool,U32.is_eq(c,92),False{},slash) : Failure<U32,J.str.read(False{},_,c,tail,o,n)>
  Failed{o,J.str.expected(),{==}}

def ended(+o: U32,+n: Nat) -> Failure<U32,J.str.char(P.Cur{SNil{},o,n})>:
  Failed{o,J.str.expected(),{==}}
