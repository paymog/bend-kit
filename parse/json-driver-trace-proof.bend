import Base
import ./parse.bend as P
import ./json.bend as J

type Route is Data:
  StopRoute{}
  StepRoute{step: P.Step<J.Val,J.Fr>,cursor: P.Cur,rest: Route}

def cost(r: Route) -> Nat:
  match r:
    case StopRoute{}: 1n
    case StepRoute{s,c,t}: 1n+cost(t)

def edge(+c: P.Cur,+d: P.Cur,+step: P.Step<J.Val,J.Fr>,r: P.Res<P.Step<J.Val,J.Fr>>) -> Type:
  {r == P.Ok{step,d} : P.Res<P.Step<J.Val,J.Fr>>} & {U32.is_lt(P.off(c),P.off(d)) == True{} : Bool}

def progress(+c: P.Cur,+d: P.Cur,+step: P.Step<J.Val,J.Fr>,+r: P.Res<P.Step<J.Val,J.Fr>>,h: edge(c,d,step,r)) ->
    {P.progress(P.Step<J.Val,J.Fr>,P.off(c),r) == P.Ok{step,d} : P.Res<P.Step<J.Val,J.Fr>>}:
  P.Cur{+s,+o,+n} = d
  (ok,inc) = h
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,r,P.Ok{step,P.Cur{s,o,n}},ok) :
    {P.progress(P.Step<J.Val,J.Fr>,P.off(c),_) == P.Ok{step,P.Cur{s,o,n}} : P.Res<P.Step<J.Val,J.Fr>>}
  %Equal.sym(Bool,U32.is_lt(P.off(c),o),True{},inc) :
    {P.progress.if(P.Step<J.Val,J.Fr>,_,step,P.Cur{s,o,n},o) == P.Ok{step,P.Cur{s,o,n}} : P.Res<P.Step<J.Val,J.Fr>>}
  {==}

def accepts(r: Route,s: P.Step<J.Val,J.Fr>,+c: P.Cur,stack: List<&2,J.Fr>,+v: J.Val,+end: P.Cur) -> Type:
  match r s stack:
    case StopRoute{} P.Leaf{x} Nil{}:
      {x == v : J.Val} & {c == end : P.Cur}
    case StepRoute{+step,+d,t} P.Open{f} stk:
      edge(c,d,step,J.open(c)) & accepts(t,step,d,Con{f,stk},v,end)
    case StepRoute{+step,+d,t} P.Leaf{x} Con{f,stk}:
      edge(c,d,step,J.next(f,x,c)) & accepts(t,step,d,stk,v,end)
    case _ _ _: Empty

def run(r: Route,+s: P.Step<J.Val,J.Fr>,+c: P.Cur,+stack: List<&2,J.Fr>,+v: J.Val,+end: P.Cur,+spare: Nat,
    trace: accepts(r,s,c,stack,v,end)) ->
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,Nat.add(cost(r),spare),P.Ok{s,c},stack) == P.Ok{v,end} : P.Res<J.Val>}:
  match r s stack:
    case StopRoute{} P.Leaf{+x} Nil{}:
      (val,cursor) = trace
      %val : {P.Ok{x,c} == P.Ok{_,end} : P.Res<J.Val>}
      %cursor : {P.Ok{x,c} == P.Ok{x,_} : P.Res<J.Val>}
      {==}
    case StepRoute{+step,+d,+t} P.Open{+f} +stk:
      (ok,rest) = trace
      %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,P.progress(P.Step<J.Val,J.Fr>,P.off(c),J.open(c)),P.Ok{step,d},progress(c,d,step,J.open(c),ok)) :
        {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,Nat.add(cost(t),spare),_,Con{f,stk}) == P.Ok{v,end} : P.Res<J.Val>}
      run(t,step,d,Con{f,stk},v,end,spare,rest)
    case StepRoute{+step,+d,+t} P.Leaf{+x} Con{+f,+stk}:
      (ok,rest) = trace
      %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,P.progress(P.Step<J.Val,J.Fr>,P.off(c),J.next(f,x,c)),P.Ok{step,d},progress(c,d,step,J.next(f,x,c),ok)) :
        {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,Nat.add(cost(t),spare),_,stk) == P.Ok{v,end} : P.Res<J.Val>}
      run(t,step,d,stk,v,end,spare,rest)
    case StopRoute{} P.Leaf{x} Con{f,stk}: match trace:
    case StopRoute{} P.Open{f} stk: match trace:
    case StepRoute{step,d,t} P.Leaf{x} Nil{}: match trace:

def start(+r: Route,+c: P.Cur,+d: P.Cur,+s: P.Step<J.Val,J.Fr>,+v: J.Val,+end: P.Cur,+spare: Nat,
    budget: {Nat.add(cost(r),spare) == 1n+P.fuel(c) : Nat},opened: edge(c,d,s,J.open(c)),trace: accepts(r,s,d,Nil{},v,end)) ->
    {P.rec(~J.Val,~J.Fr,~J.open,~J.next,c) == P.Ok{v,end} : P.Res<J.Val>}:
  %budget : {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,_,P.progress(P.Step<J.Val,J.Fr>,P.off(c),J.open(c)),Nil{}) == P.Ok{v,end} : P.Res<J.Val>}
  %Equal.sym(P.Res<P.Step<J.Val,J.Fr>>,P.progress(P.Step<J.Val,J.Fr>,P.off(c),J.open(c)),P.Ok{s,d},progress(c,d,s,J.open(c),opened)) :
    {P.rec.go(~J.Val,~J.Fr,~J.open,~J.next,Nat.add(cost(r),spare),_,Nil{}) == P.Ok{v,end} : P.Res<J.Val>}
  run(r,s,d,Nil{},v,end,spare,trace)
