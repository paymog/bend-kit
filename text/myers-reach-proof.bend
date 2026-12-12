import Base
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

# A diagonal uses x as its single coordinate; probe tests the next paired edge.
def reach(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+x: Nat) -> Nat:
  match fuel:
    case 0n: x
    case 1n+p: Bool.pick(Nat,probe(env,x),reach(~E,~probe,env,p,1n+x),x)

def pick_refl(ok: Bool,+x: Nat,+y: Nat,h: N.le(x,y)) -> N.le(x,Bool.pick(Nat,ok,y,x)):
  match ok:
    case True{}: h
    case False{}: N.le_refl(x)

def reach_ge(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+x: Nat) -> N.le(x,reach(~E,~probe,env,fuel,x)):
  match fuel:
    case 0n: N.le_refl(x)
    case 1n+ +p:
      pick_refl(probe(env,x),x,reach(~E,~probe,env,p,1n+x),N.le_trans(x,1n+x,reach(~E,~probe,env,p,1n+x),N.le_of_lt(x,1n+x,N.lt_succ_self(x)),reach_ge(~E,~probe,env,p,1n+x)))

def pick_le(ok: Bool,+a: Nat,+b: Nat,+x: Nat,h: N.le(a,b)) -> N.le(Bool.pick(Nat,ok,a,x),Bool.pick(Nat,ok,b,x)):
  match ok:
    case True{}: h
    case False{}: N.le_refl(x)

def more(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+x: Nat) -> N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,1n+fuel,x)):
  match fuel:
    case 0n: reach_ge(~E,~probe,env,1n,x)
    case 1n+ +p: pick_le(probe(env,x),reach(~E,~probe,env,p,1n+x),reach(~E,~probe,env,1n+p,1n+x),x,more(~E,~probe,env,p,1n+x))

def cases_next(ok: Bool,+x: Nat,+s: Nat,+t: Nat,base: N.le(x,t),step: N.le(s,t)) -> N.le(Bool.pick(Nat,ok,s,x),t):
  match ok:
    case True{}: step
    case False{}: base

def next(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+x: Nat) -> N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,1n+x)):
  match fuel:
    case 0n: N.le_of_lt(x,1n+x,N.lt_succ_self(x))
    case 1n+ +p:
      +t = reach(~E,~probe,env,1n+p,1n+x)
      cases_next(probe(env,x),x,reach(~E,~probe,env,p,1n+x),t,N.le_trans(x,1n+x,t,N.le_of_lt(x,1n+x,N.lt_succ_self(x)),reach_ge(~E,~probe,env,1n+p,1n+x)),more(~E,~probe,env,p,1n+x))

def offset(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,d: Nat,+x: Nat) -> N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,Nat.add(d,x))):
  match d:
    case 0n: N.le_refl(reach(~E,~probe,env,fuel,x))
    case 1n+ +p:
      +y = Nat.add(p,x)
      N.le_trans(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,y),reach(~E,~probe,env,fuel,1n+y),offset(~E,~probe,env,fuel,p,x),next(~E,~probe,env,fuel,y))

def monotone(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,+x: Nat,+y: Nat,h: N.le(x,y)) -> N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,y)):
  %N.sub_add_cancel(y,x,h) : N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,_))
  offset(~E,~probe,env,fuel,Nat.sub(y,x),x)

def Run(-probe: Nat -> Bool,n: Nat,+x: Nat) -> Data:
  match n:
    case 0n: Unit
    case 1n+p: +Sigma<{probe(x) == True{} : Bool},_ => Run(probe,p,1n+x)>

def step(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,+x: Nat,e: {probe(env,x) == True{} : Bool}) ->
  {reach(~E,~probe,env,1n+fuel,x) == reach(~E,~probe,env,fuel,1n+x) : Nat}:
  %Equal.sym(Bool,probe(env,x),True{},e) : {Bool.pick(Nat,_,reach(~E,~probe,env,fuel,1n+x),x) == reach(~E,~probe,env,fuel,1n+x) : Nat}
  {==}

def maximal(~E: Data,~probe: E -> Nat -> Bool,+env: E,n: Nat,fuel: Nat,+x: Nat,limit: N.le(n,fuel),h: Run(probe(env),n,x)) ->
  N.le(Nat.add(n,x),reach(~E,~probe,env,fuel,x)):
  match n fuel:
    case 0n _:
      reach_ge(~E,~probe,env,fuel,x)
    case 1n+ +p 0n:
      Empty.absurd(N.le(1n+Nat.add(p,x),x),P.ft(limit))
    case 1n+ +p 1n+ +f:
      (here,rest) = h
      %Equal.sym(Nat,reach(~E,~probe,env,1n+f,x),reach(~E,~probe,env,f,1n+x),step(~E,~probe,env,f,x,here)) : N.le(1n+Nat.add(p,x),_)
      %N.add_comm(p,1n) : N.le(Nat.add(_,x),reach(~E,~probe,env,f,1n+x))
      %Equal.sym(Nat,Nat.add(Nat.add(p,1n),x),Nat.add(p,1n+x),N.add_assoc(p,1n,x)) : N.le(_,reach(~E,~probe,env,f,1n+x))
      maximal(~E,~probe,env,p,f,1n+x,N.le_of_succ_le_succ(p,f,limit),rest)

def start(down: Bool,+lo: Nat,+hi: Nat) -> Nat:
  Bool.pick(Nat,down,hi,1n+lo)

def from_down(k: Bool,+lo: Nat,+hi: Nat,h: {Nat.is_lt(lo,hi) == k : Bool}) ->
  N.le(1n+lo,start(k,lo,hi)) & N.le(hi,start(k,lo,hi)):
  match k:
    case True{}: (N.succ_le_of_lt(lo,hi,h),N.le_refl(hi))
    case False{}:
      (N.le_refl(1n+lo),N.le_trans(hi,lo,1n+lo,N.le_of_not_lt(lo,hi,h),N.le_of_lt(lo,1n+lo,N.lt_succ_self(lo))))

def dominate_at(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,+lo: Nat,+hi: Nat,+x: Nat,+y: Nat,+s: Nat,
  left: N.le(x,1n+lo),right: N.le(y,hi),choices: N.le(1n+lo,s) & N.le(hi,s)) ->
  N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,s)) & N.le(reach(~E,~probe,env,fuel,y),reach(~E,~probe,env,fuel,s)):
  (a,b) = choices
  (monotone(~E,~probe,env,fuel,x,s,N.le_trans(x,1n+lo,s,left,a)),monotone(~E,~probe,env,fuel,y,s,N.le_trans(y,hi,s,right,b)))

def dominates(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,+lo: Nat,+hi: Nat,+x: Nat,+y: Nat,
  left: N.le(x,1n+lo),right: N.le(y,hi)) ->
  N.le(reach(~E,~probe,env,fuel,x),reach(~E,~probe,env,fuel,start(Nat.is_lt(lo,hi),lo,hi))) &
  N.le(reach(~E,~probe,env,fuel,y),reach(~E,~probe,env,fuel,start(Nat.is_lt(lo,hi),lo,hi))):
  +s = start(Nat.is_lt(lo,hi),lo,hi)
  dominate_at(~E,~probe,env,fuel,lo,hi,x,y,s,left,right,from_down(Nat.is_lt(lo,hi),lo,hi,{==}))

type Found<-probe: Nat -> Bool,-x: Nat,-fuel: Nat,-end: Nat> is Data:
  Found{length: Nat, fits: N.le(length,fuel), lands: {Nat.add(length,x) == end : Nat}, path: Run(probe,length,x)}

def prepend(~E: Data,~probe: E -> Nat -> Bool,+env: E,+fuel: Nat,+x: Nat,+end: Nat,edge: {probe(env,x) == True{} : Bool},
  got: Found<probe(env),1n+x,fuel,end>) -> Found<probe(env),x,1n+fuel,end>:
  Found{+n,fit,lands,path} = got
  +e = Equal.trans(Nat,1n+Nat.add(n,x),Nat.add(n,1n+x),end,
    Equal.trans(Nat,Nat.add(Nat.add(1n,n),x),Nat.add(Nat.add(n,1n),x),Nat.add(n,1n+x),
      Equal.cong(Nat,Nat,k => Nat.add(k,x),1n+n,Nat.add(n,1n),N.add_comm(1n,n)),N.add_assoc(n,1n,x)),lands)
  Found{1n+n,N.succ_le_succ(n,fuel,fit),e,(edge,path)}

def witness_step(~E: Data,~probe: E -> Nat -> Bool,+env: E,ok: Bool,+fuel: Nat,+x: Nat,+end: Nat,edge: {probe(env,x) == ok : Bool},
  got: Found<probe(env),1n+x,fuel,end>) -> Found<probe(env),x,1n+fuel,Bool.pick(Nat,ok,end,x)>:
  match ok:
    case False{}: Found{0n,{==},{==},Unit{}}
    case True{}: prepend(~E,~probe,env,fuel,x,end,edge,got)

def attained(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+x: Nat) -> Found<probe(env),x,fuel,reach(~E,~probe,env,fuel,x)>:
  match fuel:
    case 0n: Found{0n,{==},{==},Unit{}}
    case 1n+ +p:
      witness_step(~E,~probe,env,probe(env,x),p,x,reach(~E,~probe,env,p,1n+x),{==},attained(~E,~probe,env,p,1n+x))
