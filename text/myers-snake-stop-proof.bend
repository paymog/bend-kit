import Base
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import ./myers-reach-limit-proof.bend as Limit
import bend-mathlib@0.8.0.0/nat.bend as N

def stop_case(~E: Data,~probe: E -> Nat -> Bool,+env: E,fuel: Nat,+seed: Nat,ok: Bool,
  +e: {probe(env,seed) == ok : Bool},fit: N.lt(R.reach(~E,~probe,env,fuel,seed),Nat.add(fuel,seed))) ->
  {probe(env,R.reach(~E,~probe,env,fuel,seed)) == False{} : Bool}:
  match fuel ok:
    case 0n _:
      Empty.absurd({probe(env,seed) == False{} : Bool},N.lt_irrefl(seed)(fit))
    case 1n+ +f False{}:
      %Equal.sym(Nat,R.reach(~E,~probe,env,1n+f,seed),seed,Limit.stopped(~E,~probe,env,f,seed,e)) : {probe(env,_) == False{} : Bool}
      e
    case 1n+ +f True{}:
      +next = R.reach(~E,~probe,env,f,1n+seed)
      +step = R.step(~E,~probe,env,f,seed,e)
      %Equal.sym(Nat,R.reach(~E,~probe,env,1n+f,seed),next,step) : {probe(env,_) == False{} : Bool}
      stop_case(~E,~probe,env,f,1n+seed,probe(env,1n+seed),{==},
        (%Equal.sym(Nat,Nat.add(f,1n+seed),1n+Nat.add(f,seed),N.add_succ(f,seed)) : N.lt(next,_); %step : N.lt(_,1n+Nat.add(f,seed)); fit))

def stop(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat,
  fit: N.lt(F.best(~E,~probe,env,f,d,i),f)) -> {probe(env,d,i,F.best(~E,~probe,env,f,d,i)) == False{} : Bool}:
  +s = F.seed(~E,~probe,env,f,d,i)
  +reach = R.reach(~F.At<E>,~F.at(~E,~probe),F.At{env,d,i},f,s)
  +e = F.stop(~E,~probe,env,f,d,i)
  %e : {probe(env,d,i,_) == False{} : Bool}
  stop_case(~F.At<E>,~F.at(~E,~probe),F.At{env,d,i},f,s,probe(env,d,i,s),{==},
    N.lt_of_lt_of_le(reach,f,Nat.add(f,s),(%Equal.sym(Nat,reach,F.best(~E,~probe,env,f,d,i),e) : N.lt(_,f); fit),N.le_add_right(f,s)))

def at_offset(-probe: Nat -> Bool,n: Nat,+j: Nat,+x: Nat,fit: N.lt(j,n),run: R.Run(probe,n,x)) ->
  {probe(Nat.add(j,x)) == True{} : Bool}:
  match n j:
    case 0n _:
      Empty.absurd({probe(Nat.add(j,x)) == True{} : Bool},N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,j,0n,N.zero_le(j),fit)))
    case 1n+ +k 0n:
      (h,_) = run
      h
    case 1n+ +k 1n+ +l:
      (_,t) = run
      %N.add_succ(l,x) : {probe(_) == True{} : Bool}
      at_offset(probe,k,l,1n+x,N.lt_of_succ_lt_succ(l,k,fit),t)

def at_index(-probe: Nat -> Bool,+n: Nat,+x: Nat,+y: Nat,lo: N.le(x,y),up: N.lt(y,Nat.add(n,x)),run: R.Run(probe,n,x)) ->
  {probe(y) == True{} : Bool}:
  +j = Nat.sub(y,x)
  +e = N.sub_add_cancel(y,x,lo)
  %e : {probe(_) == True{} : Bool}
  at_offset(probe,n,j,x,N.lt_of_add_lt_add_right(j,n,x,(%Equal.sym(Nat,Nat.add(j,x),y,e) : N.lt(_,Nat.add(n,x)); up)),run)
