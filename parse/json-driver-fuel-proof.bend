import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-driver-trace-proof.bend as T
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def span(+c: P.Cur) -> Nat:
  U32.to_nat(P.off(c))

def step_le(+x: Nat,+y: Nat,+k: Nat,+z: Nat,inc: N.lt(x,y),rest: N.le(Nat.add(k,y),1n+z)) ->
    N.le(Nat.add(1n+k,x),1n+z):
  %N.add_succ(k,x) : N.le(_,1n+z)
  N.le_trans(Nat.add(k,1n+x),Nat.add(k,y),1n+z,N.add_le_add_left(1n+x,y,k,N.succ_le_of_lt(x,y,inc)),rest)

def index_lt(+c: P.Cur,+d: P.Cur,h: {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool}) -> N.lt(span(c),span(d)):
  %L.u32_is_lt_nat(P.off(c),P.off(d)) : {_ == True{} : Bool}
  h

def prepend(-H: Type,-A: Type,+c: P.Cur,+d: P.Cur,+k: Nat,+end: P.Cur,hit: H,
    +inc: {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool},rest: A & N.le(Nat.add(k,span(d)),1n+span(end))) ->
    ((H & {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool}) & A) & N.le(Nat.add(1n+k,span(c)),1n+span(end)):
  (witness,room) = rest
  (((hit,inc),witness),step_le(span(c),span(d),k,span(end),index_lt(c,d,inc),room))

def bound(r: T.Route,+s: P.Step<J.Val,J.Fr>,+c: P.Cur,+stack: List<&2,J.Fr>,+v: J.Val,+end: P.Cur,trace: T.accepts(r,s,c,stack,v,end)) ->
    T.accepts(r,s,c,stack,v,end) & N.le(Nat.add(T.cost(r),span(c)),1n+span(end)):
  match r s stack:
    case T.StopRoute{} P.Leaf{x} Nil{}:
      (val,+cursor) = trace
      ((val,cursor),(%cursor : N.le(1n+span(c),1n+span(_)); N.le_refl(1n+span(c))))
    case T.StepRoute{+step,+d,+t} P.Open{+f} +stk:
      ((hit,inc),rest) = trace
      prepend({J.open(c) == P.Ok{step,d} : P.Res<P.Step<J.Val,J.Fr>>},T.accepts(t,step,d,Con{f,stk},v,end),
        c,d,T.cost(t),end,hit,inc,bound(t,step,d,Con{f,stk},v,end,rest))
    case T.StepRoute{+step,+d,+t} P.Leaf{+x} Con{+f,+stk}:
      ((hit,inc),rest) = trace
      prepend({J.next(f,x,c) == P.Ok{step,d} : P.Res<P.Step<J.Val,J.Fr>>},T.accepts(t,step,d,stk,v,end),
        c,d,T.cost(t),end,hit,inc,bound(t,step,d,stk,v,end,rest))
    case T.StopRoute{} P.Leaf{x} Con{f,stk}: match trace:
    case T.StopRoute{} P.Open{f} stk: match trace:
    case T.StepRoute{step,d,t} P.Leaf{x} Nil{}: match trace:

def size(+k: Nat,+x: Nat,+y: Nat,+len: Nat,h: N.le(Nat.add(k,x),1n+y),within: N.le(y,len)) -> N.le(k,1n+len):
  +kx = Nat.add(k,x)
  +z : Nat = 1n+len
  N.le_trans(k,kx,z,N.le_add_right(k,x),N.le_trans(kx,1n+y,z,h,N.succ_le_succ(y,len,within)))

def run_bounded(+text: String,+r: T.Route,+d: P.Cur,+s: P.Step<J.Val,J.Fr>,+v: J.Val,+end: P.Cur,
    opened: T.edge(P.start(text),d,s,J.open(P.start(text))),within: N.le(span(end),String.length(text)),
    bundle: T.accepts(r,s,d,Nil{},v,end) & N.le(Nat.add(T.cost(r),span(d)),1n+span(end))) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(text)) == P.Ok{v,end} : P.Res<J.Val>}:
  (witness,room) = bundle
  +k = T.cost(r)
  +n : Nat = 1n+String.length(text)
  +enough = size(k,span(d),span(end),String.length(text),room,within)
  T.start(r,P.start(text),d,s,v,end,Nat.sub(n,k),N.add_sub_of_le(k,n,enough),opened,witness)

def start(+text: String,+r: T.Route,+d: P.Cur,+s: P.Step<J.Val,J.Fr>,+v: J.Val,+end: P.Cur,
    opened: T.edge(P.start(text),d,s,J.open(P.start(text))),trace: T.accepts(r,s,d,Nil{},v,end),
    within: N.le(span(end),String.length(text))) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(text)) == P.Ok{v,end} : P.Res<J.Val>}:
  run_bounded(text,r,d,s,v,end,opened,within,bound(r,s,d,Nil{},v,end,trace))

def finish(+text: String,+v: J.Val,+end: P.Cur,+tail: String,+o: U32,+n: Nat,
    run: {P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(text)) == P.Ok{v,end} : P.Res<J.Val>},
    trailing: {J.ws(end) == P.Ok{tail,P.Cur{SNil{},o,n}} : P.Res<String>}) ->
    {J.parse(text) == Some{v} : Maybe<&2,J.Val>}:
  %Equal.sym(P.Res<J.Val>,P.rec(~J.Val,~J.Fr,~J.open,~J.next,P.start(text)),P.Ok{v,end},run) :
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.a(~J.Val,~String,~J.ws,_))) == Some{v} : Maybe<&2,J.Val>}
  %Equal.sym(P.Res<String>,J.ws(end),P.Ok{tail,P.Cur{SNil{},o,n}},trailing) :
    {J.maybe(P.keep.a(~J.Val,~Unit,~P.eof,P.keep.b(J.Val,String,v,_))) == Some{v} : Maybe<&2,J.Val>}
  {==}
