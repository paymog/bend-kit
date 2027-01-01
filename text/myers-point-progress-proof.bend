import Base
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-first-round-proof.bend as NatCase
import ./myers-frontier-proof.bend as F
import ./myers-index-probe-proof.bend as W
import ./myers-match-proof.bend as M
import ./myers-odd-split-proof.bend as Odd
import ./myers-optimal-split-proof.bend as Opt
import ./myers-reach-proof.bend as Reach
import ./myers-point-optimum-proof.bend as Pt
import ./myers-split-progress-proof.bend as Progress
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

type NonemptyMismatch<-a: C.Chars(),-b: C.Chars()> is Data:
  Mismatch{old: N.lt(0n,W.width(a)),new: N.lt(0n,W.width(b)),different: {M.test(a,b,0n,0n,0n) == False{} : Bool}}

def positive(a: C.Chars(),b: C.Chars(),need: NonemptyMismatch<a,b>) -> N.lt(0n,I.optimal(a,b)):
  match a b:
    case Nil{} _:
      Mismatch{old,_,_} = need
      Empty.absurd(N.lt(0n,I.optimal(Nil{},b)),N.lt_irrefl(0n)(old))
    case Con{+x,+xs} Nil{}:
      Mismatch{_,new,_} = need
      Empty.absurd(N.lt(0n,I.optimal(x <> xs,Nil{})),N.lt_irrefl(0n)(new))
    case Con{+x,+xs} Con{+y,+ys}:
      Mismatch{_,_,diff} = need
      +d = I.optimal(xs,y <> ys)
      +i = I.optimal(x <> xs,ys)
      +s = I.optimal(xs,ys)
      %Equal.sym(Bool,Char.is_eq(x,y),False{},diff) : N.lt(0n,I.cell(_,d,i,s))
      +hd = N.succ_le_succ(0n,d,N.zero_le(d))
      +hi = N.succ_le_succ(0n,i,N.zero_le(i))
      +h : N.le(1n,Nat.min(1n+d,1n+i)) = (
        %Equal.sym(Bool,Nat.is_le(1n,Nat.min(1n+d,1n+i)),Bool.and(Nat.is_le(1n,1n+d),Nat.is_le(1n,1n+i)),N.le_min(1n,1n+d,1n+i)) : {_ == True{} : Bool};
        %Equal.sym(Bool,Nat.is_le(1n,1n+d),True{},hd) : {Bool.and(_,Nat.is_le(1n,1n+i)) == True{} : Bool}; hi)
      N.lt_of_lt_of_le(0n,1n,Nat.min(1n+d,1n+i),N.lt_succ_self(0n),h)

def origin(fuel: Nat,+a: C.Chars(),+b: C.Chars(),stop: {M.test(a,b,0n,0n,0n) == False{} : Bool}) -> {Odd.end(a,b,fuel,0n,0n) == 0n : Nat}:
  match fuel:
    case 0n: {==}
    case 1n+ +k:
      +env : M.Inputs = M.Inputs{a,b}
      +next = Reach.reach(~F.At<M.Inputs>,~F.at(~M.Inputs,~M.probe),F.At{env,0n,0n},k,1n)
      %Equal.sym(Bool,M.test(a,b,0n,0n,0n),False{},stop) : {Bool.pick(Nat,_,next,0n) == 0n : Nat}
      {==}

def Score(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat) -> Data:
  +s = Odd.seed(a,b,W.width(a),d,i)
  Progress.Interior<Nat.add(Nat.add(d,s),Nat.add(i,s)),Nat.add(W.width(a),W.width(b))>

def two_sizes(+a: Nat,+b: Nat,ha: N.lt(0n,a),hb: N.lt(0n,b)) -> Progress.Interior<1n,Nat.add(a,b)>:
  +lo = N.add_le_add(1n,1n,a,b,N.succ_le_of_lt(0n,a,ha),N.succ_le_of_lt(0n,b,hb))
  Progress.Interior{N.lt_succ_self(0n),N.lt_of_lt_of_le(1n,2n,Nat.add(a,b),N.lt_succ_self(1n),lo)}

def one_del(+a: C.Chars(),+b: C.Chars(),+k: Nat,e: {k == 0n : Nat},need: NonemptyMismatch<a,b>) -> Score(a,b,1n+k,0n):
  Mismatch{ha,hb,stop} = need
  %Equal.sym(Nat,k,0n,e) : Score(a,b,1n+_,0n)
  %Equal.sym(Nat,Odd.end(a,b,W.width(a),0n,0n),0n,origin(W.width(a),a,b,stop)) :
    Progress.Interior<Nat.add(Nat.add(1n,_),_),Nat.add(W.width(a),W.width(b))>
  two_sizes(W.width(a),W.width(b),ha,hb)

def one_ins(+a: C.Chars(),+b: C.Chars(),+k: Nat,e: {k == 0n : Nat},need: NonemptyMismatch<a,b>) -> Score(a,b,0n,1n+k):
  Mismatch{ha,hb,stop} = need
  %Equal.sym(Nat,k,0n,e) : Score(a,b,0n,1n+_)
  %Equal.sym(Nat,Odd.end(a,b,W.width(a),0n,0n),0n,origin(W.width(a),a,b,stop)) :
    Progress.Interior<Nat.add(_,Nat.add(1n,_)),Nat.add(W.width(a),W.width(b))>
  two_sizes(W.width(a),W.width(b),ha,hb)

def too_many(+k: Nat,+j: Nat,e: {Nat.add(1n+k,1n+j) == 1n : Nat}) -> Empty:
  +p = Equal.cong(Nat,Nat,NatCase.pred,Nat.add(1n+k,1n+j),1n,e)
  +h : {1n+Nat.add(k,j) == 0n : Nat} = (%N.add_succ(k,j) : {_ == 0n : Nat}; p)
  P.ft(Equal.cong(Nat,Bool,NatCase.is_positive,0n,1n+Nat.add(k,j),Equal.sym(Nat,1n+Nat.add(k,j),0n,h)))

def one(+a: C.Chars(),+b: C.Chars(),d: Nat,i: Nat,eq: {Nat.add(d,i) == 1n : Nat},need: NonemptyMismatch<a,b>) ->
  Progress.Interior<Nat.add(Nat.add(d,Odd.seed(a,b,W.width(a),d,i)),Nat.add(i,Odd.seed(a,b,W.width(a),d,i))),Nat.add(W.width(a),W.width(b))>:
  match d i:
    case 0n 0n: Empty.absurd(Progress.Interior<0n,Nat.add(W.width(a),W.width(b))>,P.ft(Equal.cong(Nat,Bool,NatCase.is_positive,0n,1n,eq)))
    case 1n+ +k 0n:
      one_del(a,b,k,Equal.trans(Nat,k,Nat.add(k,0n),0n,Equal.sym(Nat,Nat.add(k,0n),k,N.add_zero(k)),Equal.cong(Nat,Nat,NatCase.pred,1n+Nat.add(k,0n),1n,eq)),need)
    case 0n 1n+ +k: one_ins(a,b,k,Equal.cong(Nat,Nat,NatCase.pred,1n+k,1n,eq),need)
    case 1n+ +k 1n+ +j: Empty.absurd(Progress.Interior<Nat.add(Nat.add(1n+k,Odd.seed(a,b,W.width(a),1n+k,1n+j)),Nat.add(1n+j,Odd.seed(a,b,W.width(a),1n+k,1n+j))),Nat.add(W.width(a),W.width(b))>,too_many(k,j,eq))

def nonzero(+k: Nat) -> N.lt(0n,1n+k):
  N.lt_of_le_of_lt(0n,k,1n+k,N.zero_le(k),N.lt_succ_self(k))

def odd_progress(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,q: Nat,step: {Nat.add(d,i) == 1n+q : Nat},
  equal: {Nat.add(Nat.add(d,i),q) == I.optimal(a,b) : Nat},need: NonemptyMismatch<a,b>,
  score: Opt.Optimal<a,b,Nat.add(d,Odd.seed(a,b,W.width(a),d,i)),Nat.add(i,Odd.seed(a,b,W.width(a),d,i)),Nat.add(d,i),q>) -> Score(a,b,d,i):
  match q:
    case 0n: one(a,b,d,i,step,need)
    case 1n+ +k:
      +p = Nat.add(d,i)
      +s = Odd.seed(a,b,W.width(a),d,i)
      +q0 : Nat = 1n+k
      Opt.interior(a,b,d,i,s,q0,(%Equal.sym(Nat,p,1n+q0,step) : N.lt(0n,_); nonzero(q0)),
        nonzero(k),(%equal : N.le(Nat.add(p,q0),_); N.le_refl(Nat.add(p,q0))),score)

def even_progress(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,q: Nat,+same: {Nat.add(d,i) == q : Nat},
  equal: {Nat.add(Nat.add(d,i),q) == I.optimal(a,b) : Nat},need: NonemptyMismatch<a,b>,
  score: Opt.Optimal<a,b,Nat.add(d,s),Nat.add(i,s),Nat.add(d,i),q>) ->
  Progress.Interior<Nat.add(Nat.add(d,s),Nat.add(i,s)),Nat.add(W.width(a),W.width(b))>:
  match q:
    case 0n:
      +p = Nat.add(d,i)
      +zero : {I.optimal(a,b) == 0n : Nat} = (%equal : {_ == 0n : Nat}; %Equal.sym(Nat,p,0n,same) : {Nat.add(_,0n) == 0n : Nat}; {==})
      Empty.absurd(Progress.Interior<Nat.add(Nat.add(d,s),Nat.add(i,s)),Nat.add(W.width(a),W.width(b))>,
        N.lt_irrefl(0n)((%zero : N.lt(0n,_); positive(a,b,need))))
    case 1n+ +k:
      +p = Nat.add(d,i)
      +q0 : Nat = 1n+k
      Opt.interior(a,b,d,i,s,q0,(%Equal.sym(Nat,p,q0,same) : N.lt(0n,_); nonzero(k)),
        nonzero(k),(%equal : N.le(Nat.add(p,q0),_); N.le_refl(Nat.add(p,q0))),score)

def verify(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+p: Nat,+q: Nat,shape: Pt.Shape<a,b,x,y,p,q>,
  cost: {Nat.add(p,q) == I.optimal(a,b) : Nat},score: Opt.Optimal<a,b,x,y,p,q>,need: NonemptyMismatch<a,b>) ->
  Progress.Interior<Nat.add(x,y),Nat.add(W.width(a),W.width(b))>:
  match shape:
    case Pt.Odd{+d,+i,+ex,+ey,+budget,step}:
      +s = Odd.seed(a,b,W.width(a),d,i)
      +u = Nat.add(d,s)
      +v = Nat.add(i,s)
      +w = Nat.add(d,i)
      %Equal.sym(Nat,x,u,ex) : Progress.Interior<Nat.add(_,y),Nat.add(W.width(a),W.width(b))>
      %Equal.sym(Nat,y,v,ey) : Progress.Interior<Nat.add(u,_),Nat.add(W.width(a),W.width(b))>
      odd_progress(a,b,d,i,q,Equal.trans(Nat,w,p,1n+q,Equal.sym(Nat,p,w,budget),step),
        (%budget : {Nat.add(_,q) == I.optimal(a,b) : Nat}; cost),need,
        (%ex : Opt.Optimal<a,b,_,v,w,q>; %ey : Opt.Optimal<a,b,x,_,w,q>; %budget : Opt.Optimal<a,b,x,y,_,q>; score))
    case Pt.Even{+d,+i,+s,+ex,+ey,+budget,same}:
      +u = Nat.add(d,s)
      +v = Nat.add(i,s)
      +w = Nat.add(d,i)
      %Equal.sym(Nat,x,u,ex) : Progress.Interior<Nat.add(_,y),Nat.add(W.width(a),W.width(b))>
      %Equal.sym(Nat,y,v,ey) : Progress.Interior<Nat.add(u,_),Nat.add(W.width(a),W.width(b))>
      even_progress(a,b,d,i,s,q,Equal.trans(Nat,w,p,q,Equal.sym(Nat,p,w,budget),same),
        (%budget : {Nat.add(_,q) == I.optimal(a,b) : Nat}; cost),need,
        (%ex : Opt.Optimal<a,b,_,v,w,q>; %ey : Opt.Optimal<a,b,x,_,w,q>; %budget : Opt.Optimal<a,b,x,y,_,q>; score))
