import Base
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def begin(-pr: F.Probe(),+f: Nat) -> F.Path<pr,f,0n,0n,0n>:
  F.Origin{{==},{==},N.zero_le(f),Unit{}}

def delete(-pr: F.Probe(),+f: Nat,+d: Nat,+i: Nat,+s: Nat,path: F.Path<pr,f,d,i,s>) -> F.Path<pr,f,1n+d,i,s>:
  F.Delete{d,s,0n,{==},{==},path,N.zero_le(f),Unit{}}

def insert(-pr: F.Probe(),+f: Nat,+d: Nat,+i: Nat,+s: Nat,path: F.Path<pr,f,d,i,s>) -> F.Path<pr,f,d,1n+i,s>:
  F.Insert{i,s,0n,{==},{==},path,N.zero_le(f),Unit{}}

def snap(-q: Nat -> Bool,n: Nat,+x: Nat,got: R.Run(~q,n,x),hit: {q(Nat.add(n,x)) == True{} : Bool}) -> R.Run(~q,1n+n,x):
  match n:
    case 0n: (hit,Unit{})
    case 1n+ +p:
      (start,rest) = got
      (start,snap(q,p,1n+x,rest,(%Equal.sym(Nat,Nat.add(p,1n+x),1n+Nat.add(p,x),N.add_succ(p,x)) : {q(_) == True{} : Bool}; hit)))

def cast_hit(-pr: F.Probe(),+d: Nat,+i: Nat,+d2: Nat,+i2: Nat,+s: Nat,ed: {d == d2 : Nat},ei: {i == i2 : Nat},e: {pr(d,i,s) == True{} : Bool}) ->
  {pr(d2,i2,s) == True{} : Bool}:
  %ed : {pr(_,i2,s) == True{} : Bool}
  %ei : {pr(d,_,s) == True{} : Bool}
  e

def extend(-q: Nat -> Bool,+n: Nat,+x: Nat,+s: Nat,e: {s == Nat.add(n,x) : Nat},got: R.Run(~q,n,x),hit: {q(s) == True{} : Bool}) -> R.Run(~q,1n+n,x):
  snap(q,n,x,got,(%e : {q(_) == True{} : Bool}; hit))

def within(+n: Nat,+x: Nat,+s: Nat,+f: Nat,e: {s == Nat.add(n,x) : Nat},fit: N.le(1n+s,f)) -> N.le(1n+n,f):
  +lower : N.le(n,s) = (%Equal.sym(Nat,s,Nat.add(n,x),e) : N.le(n,_); N.le_add_right(n,x))
  N.le_trans(1n+n,1n+s,f,N.succ_le_succ(n,s,lower),fit)

def matched(-pr: F.Probe(),+f: Nat,+d: Nat,+i: Nat,+s: Nat,fit: N.le(1n+s,f),hit: {pr(d,i,s) == True{} : Bool},path: F.Path<pr,f,d,i,s>) ->
  F.Path<pr,f,d,i,1n+s>:
  match path:
    case F.Origin{+ed,+ei,_,run}:
      F.Origin{ed,ei,fit,extend(pr(0n,0n),s,0n,s,Equal.sym(Nat,Nat.add(s,0n),s,N.add_zero(s)),run,cast_hit(pr,d,i,0n,0n,s,ed,ei,hit))}
    case F.Delete{+dp,+x,+n,+ed,+ev,prev,_,run}:
      F.Delete{dp,x,1n+n,ed,Equal.cong(Nat,Nat,v => 1n+v,s,Nat.add(n,x),ev),prev,within(n,x,s,f,ev,fit),
        extend(pr(1n+dp,i),n,x,s,ev,run,cast_hit(pr,d,i,1n+dp,i,s,ed,{==},hit))}
    case F.Insert{+ip,+x,+n,+ei,+ev,prev,_,run}:
      F.Insert{ip,x,1n+n,ei,Equal.cong(Nat,Nat,v => 1n+v,s,Nat.add(n,x),ev),prev,within(n,x,s,f,ev,fit),
        extend(pr(d,1n+ip),n,x,s,ev,run,cast_hit(pr,d,i,d,1n+ip,s,{==},ei,hit))}
