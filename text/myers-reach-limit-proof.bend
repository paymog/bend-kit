import Base
import ./myers-reach-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def Test(-E: Data,-F: Data,-p: E -> Nat -> Bool,-q: F -> Nat -> Bool,-link: E -> F -> Nat -> Data) -> Type:
  @+a:E -> @+b:F -> @+cap:Nat -> @+x:Nat -> link(a,b,cap) -> @+fit:N.le(x,cap) -> {p(a,x) == q(b,x) : Bool}

def Stop(-E: Data,-F: Data,-p: E -> Nat -> Bool,-link: E -> F -> Nat -> Data) -> Type:
  @+a:E -> @+b:F -> @+cap:Nat -> link(a,b,cap) -> {p(a,cap) == False{} : Bool}

type Ends<-a: Nat,-b: Nat,-cap: Nat> is Data:
  Both{same: {a == b : Nat}, inside: N.le(a,cap)}

def stopped(~E: Data,~p: E -> Nat -> Bool,+env: E,+fuel: Nat,+x: Nat,e: {p(env,x) == False{} : Bool}) -> {R.reach(~E,~p,env,1n+fuel,x) == x : Nat}:
  %Equal.sym(Bool,p(env,x),False{},e) : {Bool.pick(Nat,_,R.reach(~E,~p,env,fuel,1n+x),x) == x : Nat}
  {==}

def finish(+p: Bool,+q: Bool,+x: Nat,+u: Nat,+v: Nat,+cap: Nat,e: {p == q : Bool},fit: N.le(x,cap),r: Ends<u,v,cap>) ->
  Ends<Bool.pick(Nat,p,u,x),Bool.pick(Nat,q,v,x),cap>:
  Both{eq,bound} = r
  %e : Ends<Bool.pick(Nat,p,u,x),Bool.pick(Nat,_,v,x),cap>
  %eq : Ends<Bool.pick(Nat,p,u,x),Bool.pick(Nat,p,_,x),cap>
  Both{{==},R.cases_next(p,x,u,cap,fit,bound)}

def go(~E: Data,~F: Data,~p: E -> Nat -> Bool,~q: F -> Nat -> Bool,~link: E -> F -> Nat -> Data,
  ~test: Test(E,F,p,q,link),~stop: Stop(E,F,p,link),+a: E,+b: F,+cap: Nat,+linked: link(a,b,cap),fuel: Nat,lt: Bool,+x: Nat,
  +fit: N.le(x,cap),flag: {Nat.is_lt(x,cap) == lt : Bool}) -> Ends<R.reach(~E,~p,a,fuel,x),R.reach(~F,~q,b,fuel,x),cap>:
  match fuel lt:
    case 0n _: Both{{==},fit}
    case 1n+ +k False{}:
      +end = N.le_antisymm(x,cap,fit,N.le_of_not_lt(x,cap,flag))
      +e : {p(a,x) == False{} : Bool} = (%Equal.sym(Nat,x,cap,end) : {p(a,_) == False{} : Bool}; stop(a,b,cap,linked))
      +f = Equal.trans(Bool,q(b,x),p(a,x),False{},Equal.sym(Bool,p(a,x),q(b,x),test(a,b,cap,x,linked,fit)),e)
      %Equal.sym(Nat,R.reach(~E,~p,a,1n+k,x),x,stopped(~E,~p,a,k,x,e)) : Ends<_,R.reach(~F,~q,b,1n+k,x),cap>
      %Equal.sym(Nat,R.reach(~F,~q,b,1n+k,x),x,stopped(~F,~q,b,k,x,f)) : Ends<x,_,cap>
      Both{{==},fit}
    case 1n+ +k True{}:
      finish(p(a,x),q(b,x),x,R.reach(~E,~p,a,k,1n+x),R.reach(~F,~q,b,k,1n+x),cap,test(a,b,cap,x,linked,fit),fit,
        go(~E,~F,~p,~q,~link,~test,~stop,a,b,cap,linked,k,Nat.is_lt(1n+x,cap),1n+x,N.succ_le_of_lt(x,cap,flag),{==}))

def reach(~E: Data,~F: Data,~p: E -> Nat -> Bool,~q: F -> Nat -> Bool,~link: E -> F -> Nat -> Data,
  ~test: Test(E,F,p,q,link),~stop: Stop(E,F,p,link),+a: E,+b: F,+cap: Nat,linked: link(a,b,cap),+fuel: Nat,+x: Nat,
  fit: N.le(x,cap)) -> Ends<R.reach(~E,~p,a,fuel,x),R.reach(~F,~q,b,fuel,x),cap>:
  go(~E,~F,~p,~q,~link,~test,~stop,a,b,cap,linked,fuel,Nat.is_lt(x,cap),x,fit,{==})
