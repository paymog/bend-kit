import Base
import ./indel-model-proof.bend as I
import ./myers-reach-proof.bend as R
import ./myers-clip-proof.bend as C
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as L

def take(+a: C.Chars(),+n: Nat) -> C.Chars(): List.take(&2,Char,a,n)
def drop(+a: C.Chars(),+n: Nat) -> C.Chars(): List.drop(&2,Char,a,n)

def pair(a: C.Chars(),b: C.Chars()) -> Bool:
  match a b:
    case Con{x,_} Con{y,_}: Char.is_eq(x,y)
    case _ _: False{}

def test(+a: C.Chars(),+b: C.Chars(),d: Nat,i: Nat,+p: Nat) -> Bool:
  pair(drop(a,Nat.add(d,p)),drop(b,Nat.add(i,p)))

type Inputs is Data:
  Inputs{before: C.Chars(), after: C.Chars()}

def probe(input: Inputs,+d: Nat,+i: Nat,+p: Nat) -> Bool:
  Inputs{a,b} = input
  test(a,b,d,i,p)

def take_zero(a: C.Chars()) -> {take(a,0n) == Nil{} : C.Chars()}:
  match a:
    case Nil{}: {==}
    case Con{_,_}: {==}

def drop_next(+a: C.Chars(),+d: Nat,+p: Nat,+x: Char,+t: C.Chars(),e: {drop(a,Nat.add(d,p)) == x <> t : C.Chars()}) ->
  {drop(a,Nat.add(d,1n+p)) == t : C.Chars()}:
  +n = Nat.add(d,p)
  +f = Equal.trans(Nat,Nat.add(d,1n+p),1n+n,Nat.add(n,1n),N.add_succ(d,p),N.add_comm(1n,n))
  %Equal.sym(Nat,Nat.add(d,1n+p),Nat.add(n,1n),f) : {drop(a,_) == t : C.Chars()}
  %L.drop_drop(&2,Char,a,n,1n) : {_ == t : C.Chars()}
  Equal.trans(C.Chars(),drop(drop(a,n),1n),drop(t,0n),t,
    Equal.cong(C.Chars(),C.Chars(),z => drop(z,1n),drop(a,n),x <> t,e),C.drop_zero(t))

def step(+da: C.Chars(),+db: C.Chars(),+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+n: Nat,
  ea: {drop(a,Nat.add(d,p)) == da : C.Chars()},eb: {drop(b,Nat.add(i,p)) == db : C.Chars()},ok: {pair(da,db) == True{} : Bool},
  next: Unit -> I.Witness(take(drop(a,Nat.add(d,1n+p)),n),take(drop(b,Nat.add(i,1n+p)),n),0n)) -> I.Witness(take(da,1n+n),take(db,1n+n),0n):
  match da db:
    case Nil{} _: Empty.absurd(I.Witness(take(da,1n+n),take(db,1n+n),0n),P.ft(ok))
    case Con{x,t} Nil{}: Empty.absurd(I.Witness(take(da,1n+n),take(db,1n+n),0n),P.ft(ok))
    case Con{+x,+t} Con{+y,+u}:
      I.add_same(x,y,take(t,n),take(u,n),0n,ok,
        (%drop_next(a,d,p,x,t,ea) : I.Witness(take(_,n),take(u,n),0n);
         %drop_next(b,i,p,y,u,eb) : I.Witness(take(drop(a,Nat.add(d,1n+p)),n),take(_,n),0n);
         next(Unit{})))

def matched(n: Nat,+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,run: R.Run((z => test(a,b,d,i,z)),n,p)) ->
  I.Witness(take(drop(a,Nat.add(d,p)),n),take(drop(b,Nat.add(i,p)),n),0n):
  match n:
    case 0n:
      %Equal.sym(C.Chars(),take(drop(a,Nat.add(d,p)),0n),Nil{},take_zero(drop(a,Nat.add(d,p)))) : I.Witness(_,take(drop(b,Nat.add(i,p)),0n),0n)
      %Equal.sym(C.Chars(),take(drop(b,Nat.add(i,p)),0n),Nil{},take_zero(drop(b,Nat.add(i,p)))) : I.Witness(Nil{},_,0n)
      (Nil{},({==},({==},({==},Unit{}))))
    case 1n+ +m:
      (ok,tail) = run
      step(drop(a,Nat.add(d,p)),drop(b,Nat.add(i,p)),a,b,d,i,p,m,{==},{==},ok,_ => matched(m,a,b,d,i,1n+p,tail))
