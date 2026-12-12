import Base
import ./myers-reach-proof.bend as R
import ./myers-reach-limit-proof.bend as Limit
import ./myers-frontier-proof.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def Probe(-E: Data) -> Type:
  E -> @+d: Nat -> @+i: Nat -> @+x: Nat -> Bool

def Test(-E: Data,-F: Data,-p: Probe(E),-q: Probe(F),-link: E -> F -> Nat -> Nat -> Nat -> Data) -> Type:
  @+a:E -> @+b:F -> @+md:Nat -> @+mi:Nat -> @+cap:Nat -> @+d:Nat -> @+i:Nat -> @+x:Nat ->
    link(a,b,md,mi,cap) -> N.le(d,md) -> N.le(i,mi) -> @+fit:N.le(x,cap) -> {p(a,d,i,x) == q(b,d,i,x) : Bool}

def Stop(-E: Data,-F: Data,-p: Probe(E),-link: E -> F -> Nat -> Nat -> Nat -> Data) -> Type:
  @+a:E -> @+b:F -> @+md:Nat -> @+mi:Nat -> @+cap:Nat -> @+d:Nat -> @+i:Nat ->
    link(a,b,md,mi,cap) -> N.le(d,md) -> N.le(i,mi) -> {p(a,d,i,cap) == False{} : Bool}

type Room<E: Data,F: Data,-link: E -> F -> Nat -> Nat -> Nat -> Data,-a: E,-b: F,-cap: Nat,-d: Nat,-i: Nat,-v: Nat,-j: Nat> is Data:
  Room{md: Nat, mi: Nat, ed: {d == v : Nat}, ei: {i == j : Nat}, hd: N.le(d,md), hi: N.le(i,mi), witness: link(a,b,md,mi,cap)}

def diagonal(~E: Data,~F: Data,~link: E -> F -> Nat -> Nat -> Nat -> Data,a: W.At<E>,b: W.At<F>,cap: Nat) -> Data:
  match a b:
    case W.At{ev,d,i} W.At{fv,v,j}: Room<E,F,link,ev,fv,cap,d,i,v,j>

def edge(~E: Data,~F: Data,~p: Probe(E),~q: Probe(F),~link: E -> F -> Nat -> Nat -> Nat -> Data,~test: Test(E,F,p,q,link),
  +a: W.At<E>,+b: W.At<F>,+cap: Nat,+x: Nat,proof: diagonal(~E,~F,~link,a,b,cap),+fit: N.le(x,cap)) ->
  {W.at(~E,~p,a,x) == W.at(~F,~q,b,x) : Bool}:
  match a b:
    case W.At{+ev,+d,+i} W.At{+fv,+v,+j}:
      Room{md,mi,de,ie,hd,hi,linked} = proof
      %de : {p(ev,d,i,x) == q(fv,_,j,x) : Bool}
      %ie : {p(ev,d,i,x) == q(fv,d,_,x) : Bool}
      test(ev,fv,md,mi,cap,d,i,x,linked,hd,hi,fit)

def edge_stop(~E: Data,~F: Data,~p: Probe(E),~link: E -> F -> Nat -> Nat -> Nat -> Data,~stop: Stop(E,F,p,link),
  +a: W.At<E>,+b: W.At<F>,+cap: Nat,proof: diagonal(~E,~F,~link,a,b,cap)) -> {W.at(~E,~p,a,cap) == False{} : Bool}:
  match a b:
    case W.At{ev,d,i} W.At{fv,v,j}:
      Room{md,mi,_,_,hd,hi,linked} = proof
      stop(ev,fv,md,mi,cap,d,i,linked,hd,hi)

def step(~E: Data,~F: Data,~p: Probe(E),~q: Probe(F),~link: E -> F -> Nat -> Nat -> Nat -> Data,~test: Test(E,F,p,q,link),~stop: Stop(E,F,p,link),
  +a: E,+b: F,+md: Nat,+mi: Nat,+cap: Nat,linked: link(a,b,md,mi,cap),+fuel: Nat,+d: Nat,+i: Nat,+x: Nat,+y: Nat,
  hd: N.le(d,md),hi: N.le(i,mi),r: Limit.Ends<x,y,cap>) ->
  Limit.Ends<R.reach(~W.At<E>,~W.at(~E,~p),W.At{a,d,i},fuel,x),R.reach(~W.At<F>,~W.at(~F,~q),W.At{b,d,i},fuel,y),cap>:
  Limit.Both{e,fit} = r
  %e : Limit.Ends<R.reach(~W.At<E>,~W.at(~E,~p),W.At{a,d,i},fuel,x),R.reach(~W.At<F>,~W.at(~F,~q),W.At{b,d,i},fuel,_),cap>
  Limit.reach(~W.At<E>,~W.At<F>,~W.at(~E,~p),~W.at(~F,~q),~diagonal(~E,~F,~link),~edge(~E,~F,~p,~q,~link,~test),~edge_stop(~E,~F,~p,~link,~stop),
    W.At{a,d,i},W.At{b,d,i},cap,Room{md,mi,{==},{==},hd,hi,linked},fuel,x,fit)

def max_result(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+cap: Nat,left: Limit.Ends<a,c,cap>,right: Limit.Ends<b,d,cap>) ->
  Limit.Ends<Nat.max(a,b),Nat.max(c,d),cap>:
  Limit.Both{ea,ha} = left
  Limit.Both{eb,hb} = right
  %ea : Limit.Ends<Nat.max(a,b),Nat.max(_,d),cap>
  %eb : Limit.Ends<Nat.max(a,b),Nat.max(a,_),cap>
  Limit.Both{{==},W.max_bound(a,b,cap,ha,hb)}

def prior(+x: Nat,+cap: Nat,h: N.le(1n+x,cap)) -> N.le(x,cap):
  N.le_trans(x,1n+x,cap,N.le_succ(x),h)

def best(~E: Data,~F: Data,~p: Probe(E),~q: Probe(F),~link: E -> F -> Nat -> Nat -> Nat -> Data,~test: Test(E,F,p,q,link),~stop: Stop(E,F,p,link),
  +a: E,+b: F,+md: Nat,+mi: Nat,+cap: Nat,+linked: link(a,b,md,mi,cap),+fuel: Nat,d: Nat,i: Nat,+hd: N.le(d,md),+hi: N.le(i,mi)) ->
  Limit.Ends<W.best(~E,~p,a,fuel,d,i),W.best(~F,~q,b,fuel,d,i),cap>:
  match d i:
    case 0n 0n: step(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,0n,0n,0n,0n,hd,hi,Limit.Both{{==},N.zero_le(cap)})
    case 1n+ +j 0n: step(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,1n+j,0n,W.best(~E,~p,a,fuel,j,0n),W.best(~F,~q,b,fuel,j,0n),hd,hi,
      best(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,j,0n,prior(j,md,hd),hi))
    case 0n 1n+ +k: step(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,0n,1n+k,W.best(~E,~p,a,fuel,0n,k),W.best(~F,~q,b,fuel,0n,k),hd,hi,
      best(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,0n,k,hd,prior(k,mi,hi)))
    case 1n+ +j 1n+ +k:
      +u = W.best(~E,~p,a,fuel,j,1n+k)
      +v = W.best(~E,~p,a,fuel,1n+j,k)
      +w = W.best(~F,~q,b,fuel,j,1n+k)
      +z = W.best(~F,~q,b,fuel,1n+j,k)
      step(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,1n+j,1n+k,Nat.max(u,v),Nat.max(w,z),hd,hi,
        max_result(u,v,w,z,cap,best(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,j,1n+k,prior(j,md,hd),hi),
          best(~E,~F,~p,~q,~link,~test,~stop,a,b,md,mi,cap,linked,fuel,1n+j,k,hd,prior(k,mi,hi))))
