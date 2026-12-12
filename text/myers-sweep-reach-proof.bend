import Base
import ./text.bend as T
import ./myers-cell-proof.bend as C
import ./myers-coordinate-proof.bend as K
import ./myers-diagonal-proof.bend as D
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import ./myers-snake-proof.bend as S
import ./myers-sweep-replay-proof.bend as Sweep
import ./myers-wave-proof.bend as W

def advancing(ok: Bool,+n: Nat,+x: U32) ->
  {S.advance(Bool.pick(Nat,ok,1n+n,0n),x) == Bool.pick(U32,ok,S.advance(n,U32.add(x,1)),x) : U32}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def map_pick(ok: Bool,+d: U32,+x: Nat,+y: Nat) ->
  {Bool.pick(U32,ok,K.axis(d,x),K.axis(d,y)) == K.axis(d,Bool.pick(Nat,ok,x,y)) : U32}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def loop(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,
  fuel: Nat,+d: Nat,+i: Nat,+p: Nat) ->
  {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,fuel,rev,g,K.axis(U32.from_nat(d),p),K.axis(U32.from_nat(i),p)) ==
    K.axis(U32.from_nat(d),R.reach(~F.At<D.Env<E>>,~F.at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b)),F.At{D.Env{lookup_state,rev,g},d,i},fuel,p)) : U32}:
  match fuel:
    case 0n: {==}
    case 1n+ +f:
      +dw = U32.from_nat(d)
      +iw = U32.from_nat(i)
      +x = K.axis(dw,p)
      +y = K.axis(iw,p)
      +u = U32.add(x,1)
      +v = U32.add(y,1)
      +b = D.hit(~E,~A,~eq,~at_a,~at_b,rev,g,lookup_state,d,i,p)
      +walk = S.walk(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,u,v)
      +reached = R.reach(~F.At<D.Env<E>>,~F.at(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b)),F.At{D.Env{lookup_state,rev,g},d,i},f,1n+p)
      Equal.trans(U32,S.advance(Bool.pick(Nat,b,1n+walk,0n),x),Bool.pick(U32,b,S.advance(walk,u),x),K.axis(dw,Bool.pick(Nat,b,reached,p)),advancing(b,walk,x),
        Equal.trans(U32,Bool.pick(U32,b,S.advance(walk,u),x),Bool.pick(U32,b,K.axis(dw,reached),x),K.axis(dw,Bool.pick(Nat,b,reached,p)),
          Equal.cong(U32,U32,z => Bool.pick(U32,b,z,x),S.advance(walk,u),K.axis(dw,reached),
            (%Equal.sym(U32,u,K.axis(dw,1n+p),K.axis_step(dw,p)) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,_,v) == K.axis(dw,reached) : U32};
             %Equal.sym(U32,v,K.axis(iw,1n+p),K.axis_step(iw,p)) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,K.axis(dw,1n+p),_) == K.axis(dw,reached) : U32};
             loop(~E,~A,~eq,~at_a,~at_b,lookup_state,rev,g,f,d,i,1n+p))),map_pick(b,dw,reached,p)))

def endpoint(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+d: Nat,+i: Nat,+k: U32,+start: U32,
  diagonal: {k == U32.sub(U32.from_nat(d),U32.from_nat(i)) : U32},
  seed: {start == K.axis(U32.from_nat(d),F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : U32}) ->
  {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,U32.to_nat(T.geo.n(g)),rev,g,start,U32.sub(start,k)) ==
    K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : U32}:
  +dw = U32.from_nat(d)
  +iw = U32.from_nat(i)
  +f = U32.to_nat(T.geo.n(g))
  +p = F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},f,d,i)
  +x = K.axis(dw,p)
  +y = K.axis(iw,p)
  +z = F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},f,d,i)
  %Equal.sym(U32,start,x,seed) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,_,U32.sub(_,k)) == K.axis(dw,z) : U32}
  %Equal.sym(U32,k,U32.sub(dw,iw),diagonal) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,x,U32.sub(x,_)) == K.axis(dw,z) : U32}
  %Equal.sym(U32,U32.sub(x,U32.sub(dw,iw)),y,K.axis_pair(dw,iw,p)) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,x,_) == K.axis(dw,z) : U32}
  %F.stop(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},f,d,i) : {S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,f,rev,g,x,y) == K.axis(dw,_) : U32}
  loop(~E,~A,~eq,~at_a,~at_b,lookup_state,rev,g,f,d,i,p)

def cell(~E: Data,~A: Data,~eq: A -> A -> Bool,~at_a: E -> U32 -> A,~at_b: E -> U32 -> A,+lookup_state: E,+rev: Bool,+g: T.Geo,+r: U32,+d: Nat,+i: Nat,+k: U32,+xs: C.Words(),+ys: C.Words(),
  diagonal: {k == U32.sub(U32.from_nat(d),U32.from_nat(i)) : U32},
  seed: {C.start(xs,g,r,k) == K.axis(U32.from_nat(d),F.seed(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)) : U32}) ->
  {Sweep.cell(~E,~A,~eq,~at_a,~at_b,lookup_state,rev,g,r,k,xs,ys) ==
    Sweep.Row{C.write(xs,C.at(g,k),K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i))),
      W.hit(ys,g,r,k,rev,K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},U32.to_nat(T.geo.n(g)),d,i)),C.start(xs,g,r,k))} : Sweep.Row}:
  +start = C.start(xs,g,r,k)
  +fuel = U32.to_nat(T.geo.n(g))
  Equal.cong(U32,Sweep.Row,x => Sweep.Row{C.write(xs,C.at(g,k),x),W.hit(ys,g,r,k,rev,x,start)},
    S.loop(~E,~A,~eq,~at_a,~at_b,lookup_state,fuel,rev,g,start,U32.sub(start,k)),
    K.axis(U32.from_nat(d),F.best(~D.Env<E>,~D.probe(~E,~A,~eq,~at_a,~at_b),D.Env{lookup_state,rev,g},fuel,d,i)),
    endpoint(~E,~A,~eq,~at_a,~at_b,lookup_state,rev,g,d,i,k,start,diagonal,seed))
