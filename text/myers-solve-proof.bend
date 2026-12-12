import Base
import ./text.bend as T
import ./patch-replay-effect.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def Jobs() -> Data: List<&2,T.Job>
def Moves() -> Data: List<&2,T.Move>
def append(x: Moves(),y: Moves()) -> Moves(): List.append(&2,T.Move,x,y)

# One certificate constructor per executed job, with no claim about solve's result.
type Schedule<-A: Data,-eq: A -> A -> Bool,-off: U32,-ctx: T.Ctx<A>,-js: Jobs(),-n: Nat,-out: Moves()> is Type:
  AllDone{js0: {js == Nil{} : Jobs()}, n0: {n == 0n : Nat}, out0: {out == Nil{} : Moves()}}
  EmitNext{code: Moves(), rest: Jobs(), count: Nat, script: Moves(),
    jobs: {js == T.JEmit{code} <> rest : Jobs()}, size: {n == 1n+count : Nat}, result: {out == append(script,code) : Moves()},
    next: Schedule<A,eq,off,ctx,rest,count,script>}
  ExpandNext{os: U32, oe: U32, ns: U32, ne: U32, rest: Jobs(), count: Nat, state: T.Ctx<A>, pending: Jobs(),
    jobs: {js == T.JSolve{os,oe,ns,ne} <> rest : Jobs()}, size: {n == 1n+count : Nat},
    step: {T.plan.then(~A,T.plan(~A,~eq,ctx,os,oe,ns,ne,off),rest) == (state,pending) : T.Ctx<A> & Jobs()},
    next: Schedule<A,eq,off,state,pending,count,out>}

def empty(~A: Data,~eq: A -> A -> Bool,~ctx: T.Ctx<A>,fuel: Nat,+off: U32,acc: Moves()) ->
  {T.solve(~A,~eq,fuel,(ctx,Nil{}),off,acc) == acc : Moves()}:
  match fuel:
    case 0n: {==}
    case 1n+p: {==}

def run(~A: Data,~eq: A -> A -> Bool,~off: U32,~ctx: T.Ctx<A>,~js: Jobs(),~n: Nat,~out: Moves(),+extra: Nat,
  plan: Schedule<A,eq,off,ctx,js,n,out>,+acc: Moves()) ->
  {T.solve(~A,~eq,Nat.add(n,extra),(ctx,js),off,acc) == append(out,acc) : Moves()}:
  match plan:
    case AllDone{j,k,e}:
      %Equal.sym(Jobs(),js,Nil{},j) : {T.solve(~A,~eq,Nat.add(n,extra),(ctx,_),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(Nat,n,0n,k) : {T.solve(~A,~eq,Nat.add(_,extra),(ctx,Nil{}),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(Moves(),out,Nil{},e) : {T.solve(~A,~eq,extra,(ctx,Nil{}),off,acc) == append(_,acc) : Moves()}
      empty(~A,~eq,~ctx,extra,off,acc)
    case EmitNext{+code,+rest,+count,+script,j,s,e,next}:
      %Equal.sym(Jobs(),js,T.JEmit{code} <> rest,j) : {T.solve(~A,~eq,Nat.add(n,extra),(ctx,_),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(Nat,n,1n+count,s) : {T.solve(~A,~eq,Nat.add(_,extra),(ctx,T.JEmit{code} <> rest),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(Moves(),out,append(script,code),e) : {T.solve(~A,~eq,Nat.add(count,extra),(ctx,rest),off,append(code,acc)) == append(_,acc) : Moves()}
      %Equal.sym(Moves(),append(append(script,code),acc),append(script,append(code,acc)),L.append_assoc(T.Move,script,code,acc)) :
        {T.solve(~A,~eq,Nat.add(count,extra),(ctx,rest),off,append(code,acc)) == _ : Moves()}
      run(~A,~eq,~off,~ctx,~rest,~count,~script,extra,next,append(code,acc))
    case ExpandNext{+os,+oe,+ns,+ne,+rest,+count,state,+pending,j,s,step,next}:
      %Equal.sym(Jobs(),js,T.JSolve{os,oe,ns,ne} <> rest,j) : {T.solve(~A,~eq,Nat.add(n,extra),(ctx,_),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(Nat,n,1n+count,s) : {T.solve(~A,~eq,Nat.add(_,extra),(ctx,T.JSolve{os,oe,ns,ne} <> rest),off,acc) == append(out,acc) : Moves()}
      %Equal.sym(T.Ctx<A> & Jobs(),T.plan.then(~A,T.plan(~A,~eq,ctx,os,oe,ns,ne,off),rest),(state,pending),step) :
        {T.solve(~A,~eq,Nat.add(count,extra),_,off,acc) == append(out,acc) : Moves()}
      run(~A,~eq,~off,~state,~pending,~count,~out,extra,next,acc)

def within(~A: Data,~eq: A -> A -> Bool,~off: U32,~ctx: T.Ctx<A>,~js: Jobs(),~n: Nat,~out: Moves(),+fuel: Nat,+acc: Moves(),
  fit: N.le(n,fuel),plan: Schedule<A,eq,off,ctx,js,n,out>) ->
  {T.solve(~A,~eq,fuel,(ctx,js),off,acc) == append(out,acc) : Moves()}:
  +more = Nat.sub(fuel,n)
  %P.add_sub(n,fuel,fit) : {T.solve(~A,~eq,_,(ctx,js),off,acc) == append(out,acc) : Moves()}
  run(~A,~eq,~off,~ctx,~js,~n,~out,more,plan,acc)
