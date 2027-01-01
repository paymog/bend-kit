import Base
import ./myers-clip-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-index-probe-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-reach-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-snake-mirror-proof.bend as Mirror
import ./myers-snake-stop-proof.bend as Stop
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def end(+a: C.Chars(),+b: C.Chars(),+f: Nat,+d: Nat,+i: Nat) -> Nat:
  F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)

def seed(+a: C.Chars(),+b: C.Chars(),+f: Nat,+d: Nat,+i: Nat) -> Nat:
  F.seed(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)

def residual_le(+s: Nat,+r: Nat,+x: Nat,hr: N.le(r,s),meet: N.le(s,Nat.add(x,r))) -> N.le(Nat.sub(s,r),x):
  +u = Nat.sub(s,r)
  V.cancel_le(r,u,x,(%Equal.sym(Nat,Nat.add(r,u),s,P.add_sub(r,s,hr)) : N.le(_,Nat.add(r,x)); %N.add_comm(x,r) : N.le(s,_); meet))

def before_edge(+s: Nat,+r: Nat,+start: Nat,+end: Nat,+fit: N.lt(r,s),covers: N.lt(start,Nat.sub(s,r)),inside: N.le(Nat.sub(s,r),end)) ->
  N.le(start,Nat.sub(s,1n+r)) & N.lt(Nat.sub(s,1n+r),end):
  +p = Nat.sub(s,1n+r)
  +e = G.sub_step(s,r,fit)
  (N.le_of_lt_succ(start,p,(%e : N.lt(start,_); covers)),
   N.lt_of_lt_of_le(p,1n+p,end,N.lt_succ_self(p),(%e : N.le(_,end); inside)))

def span(+s: Nat,+r: Nat,fit: N.lt(r,s)) -> {s == 1n+Nat.add(Nat.sub(s,1n+r),r) : Nat}:
  +p = Nat.sub(s,1n+r)
  %Equal.sym(Nat,Nat.add(p,r),Nat.add(r,p),N.add_comm(p,r)) : {s == 1n+_ : Nat}
  Equal.sym(Nat,Nat.add(1n+r,p),s,P.add_sub(1n+r,s,N.succ_le_of_lt(r,s,fit)))

def run_edge(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+f: Nat,+x: Nat,
  +lo: N.le(seed(a,b,f,d,i),x),hi: N.lt(x,end(a,b,f,d,i)),
  found: R.Found<(z => M.test(a,b,d,i,z)),seed(a,b,f,d,i),f,end(a,b,f,d,i)>) -> {M.test(a,b,d,i,x) == True{} : Bool}:
  R.Found{+n,_,eq,run} = found
  +s = seed(a,b,f,d,i)
  Stop.at_index((z => M.test(a,b,d,i,z)),n,s,x,lo,(%Equal.sym(Nat,Nat.add(n,s),end(a,b,f,d,i),eq) : N.lt(x,_); hi),run)

def edge(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+f: Nat,+x: Nat,
  low: N.le(seed(a,b,f,d,i),x),high: N.lt(x,end(a,b,f,d,i))) -> {M.test(a,b,d,i,x) == True{} : Bool}:
  +env : M.Inputs = M.Inputs{a,b}
  +s = seed(a,b,f,d,i)
  run_edge(a,b,d,i,f,x,low,high,
    (%F.stop(~M.Inputs,~M.probe,env,f,d,i) : R.Found<(z => M.test(a,b,d,i,z)),s,f,_>;
     R.attained(~F.At<M.Inputs>,~F.at(~M.Inputs,~M.probe),F.At{env,d,i},f,s)))

def impossible(+p: Bool,no: {p == False{} : Bool},yes: {p == True{} : Bool}) -> Empty:
  P.ft(Equal.trans(Bool,False{},p,True{},Equal.sym(Bool,p,False{},no),yes))

def positive_gap(+s: Nat,+r: Nat,le: N.le(r,s),p: N.lt(0n,Nat.sub(s,r))) -> N.lt(r,s):
  +n = Nat.sub(s,r)
  +lo = N.add_lt_add_left(0n,n,r,p)
  %Equal.sym(Nat,s,Nat.add(r,n),Equal.sym(Nat,Nat.add(r,n),s,P.add_sub(r,s,le))) : N.lt(r,_)
  %N.add_zero(r) : N.lt(_,Nat.add(r,n))
  lo

def prove(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,+r: Nat,+first: Nat,
  +old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},+small: N.lt(r,s),
  +at_r: {r == end(G.rev(a),G.rev(b),I.width(a),e,j) : Nat},
  at: N.le(seed(a,b,I.width(a),d,i),Nat.sub(s,1n+r)) & N.lt(Nat.sub(s,1n+r),end(a,b,I.width(a),d,i))) -> N.le(Nat.sub(s,r),first):
  (lo,hi) = at
  +f = I.width(a)
  +p = Nat.sub(s,1n+r)
  +size : N.le(s,f) = (%Equal.sym(Nat,f,Nat.add(Nat.add(d,e),s),old) : N.le(s,_); N.le_add_left(s,Nat.add(d,e)))
  +no : {M.test(G.rev(a),G.rev(b),e,j,r) == False{} : Bool} = (
    %Equal.sym(Nat,r,end(G.rev(a),G.rev(b),f,e,j),at_r) : {M.test(G.rev(a),G.rev(b),e,j,_) == False{} : Bool};
     Stop.stop(~M.Inputs,~M.probe,M.Inputs{G.rev(a),G.rev(b)},f,e,j,(%at_r : N.lt(_,f); N.lt_of_lt_of_le(r,s,f,small,size))))
  Empty.absurd(N.le(Nat.sub(s,r),first),impossible(M.test(G.rev(a),G.rev(b),e,j,r),no,
    Mirror.mirror(a,b,d,i,e,j,p,r,s,span(s,r,small),old,new,edge(a,b,d,i,f,p,lo,hi))))

def choose(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,check: Bool,
  +old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  meet: N.le(s,Nat.add(end(a,b,I.width(a),d,i),end(G.rev(a),G.rev(b),I.width(a),e,j))),
  +inside: N.le(end(G.rev(a),G.rev(b),I.width(a),e,j),s),
  +test: {Nat.is_lt(seed(a,b,I.width(a),d,i),Nat.sub(s,end(G.rev(a),G.rev(b),I.width(a),e,j))) == check : Bool}) ->
  N.le(Nat.sub(s,end(G.rev(a),G.rev(b),I.width(a),e,j)),seed(a,b,I.width(a),d,i)):
  match check:
    case False{}: N.le_of_not_lt(seed(a,b,I.width(a),d,i),Nat.sub(s,end(G.rev(a),G.rev(b),I.width(a),e,j)),test)
    case True{}:
      +f = I.width(a)
      +r = end(G.rev(a),G.rev(b),f,e,j)
      +x = end(a,b,f,d,i)
      +first = seed(a,b,f,d,i)
      +nonzero = N.lt_of_le_of_lt(0n,first,Nat.sub(s,r),N.zero_le(first),test)
      +small : N.lt(r,s) = positive_gap(s,r,inside,nonzero)
      prove(a,b,d,i,e,j,s,r,first,old,new,small,{==},before_edge(s,r,first,x,small,test,residual_le(s,r,x,inside,meet)))

