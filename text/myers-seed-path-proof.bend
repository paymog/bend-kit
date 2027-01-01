import Base
import ./myers-frontier-proof.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N

def choose(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,+d: Nat,+i: Nat,right: Bool,+x: Nat,+y: Nat,
  test: {Nat.is_lt(x,y) == right : Bool},l: F.Path<(a => b => c => probe(env,a,b,c)),f,d,1n+i,x>,r: F.Path<(a => b => c => probe(env,a,b,c)),f,1n+d,i,y>) ->
  F.Path<(a => b => c => probe(env,a,b,c)),f,1n+d,1n+i,Nat.max(x,y)>:
  match right:
    case False{}:
      %N.le_antisymm(x,Nat.max(x,y),N.le_max_left(x,y),F.max_bound(x,y,x,N.le_refl(x),N.le_of_not_lt(x,y,test))) :
        F.Path<(a => b => c => probe(env,a,b,c)),f,1n+d,1n+i,_>
      F.Delete{d,x,0n,{==},{==},l,N.zero_le(f),Unit{}}
    case True{}:
      %N.le_antisymm(y,Nat.max(x,y),N.le_max_right(x,y),F.max_bound(x,y,y,N.le_of_lt(x,y,test),N.le_refl(y))) :
        F.Path<(a => b => c => probe(env,a,b,c)),f,1n+d,1n+i,_>
      F.Insert{i,y,0n,{==},{==},r,N.zero_le(f),Unit{}}

def attained(~E: Data,~probe: E -> @+d: Nat -> @+i: Nat -> @+p: Nat -> Bool,+env: E,+f: Nat,d: Nat,i: Nat) ->
  F.Path<(a => b => c => probe(env,a,b,c)),f,d,i,F.seed(~E,~probe,env,f,d,i)>:
  match d i:
    case 0n 0n: F.Origin{{==},{==},N.zero_le(f),Unit{}}
    case 1n+ +j 0n: F.Delete{j,F.best(~E,~probe,env,f,j,0n),0n,{==},{==},F.attained(~E,~probe,env,f,j,0n),N.zero_le(f),Unit{}}
    case 0n 1n+ +j: F.Insert{j,F.best(~E,~probe,env,f,0n,j),0n,{==},{==},F.attained(~E,~probe,env,f,0n,j),N.zero_le(f),Unit{}}
    case 1n+ +j 1n+ +k:
      +x = F.best(~E,~probe,env,f,j,1n+k)
      +y = F.best(~E,~probe,env,f,1n+j,k)
      choose(~E,~probe,env,f,j,k,Nat.is_lt(x,y),x,y,{==},F.attained(~E,~probe,env,f,j,1n+k),F.attained(~E,~probe,env,f,1n+j,k))
