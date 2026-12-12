import Base
import ./myers-clip-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-index-probe-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-meeting-bound-proof.bend as B
import ./myers-odd-split-proof.bend as Odd
import ./myers-path-script-proof.bend as Path
import ./myers-seed-path-proof.bend as Seed
import ./myers-reach-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-splice-proof.bend as S
import ./myers-split-slice-proof.bend as Slice
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

type SplitBudget<-a: C.Chars(),-b: C.Chars(),-x: Nat,-y: Nat,-front: Nat,-back: Nat> is Type:
  SplitBudget{old: N.le(x,I.width(a)),new: N.le(y,I.width(b)),
    pre: S.Budget(M.take(a,x),M.take(b,y),front),post: S.Budget(M.drop(a,x),M.drop(b,y),back)}

def part(+n: Nat,+d: Nat,+e: Nat,+p: Nat,+q: Nat,+s: Nat,full: {n == Nat.add(Nat.add(d,e),s) : Nat},half: {Nat.add(p,q) == s : Nat}) ->
  {Nat.add(Nat.add(e,q),Nat.add(d,p)) == n : Nat}:
  %Equal.sym(Nat,n,Nat.add(Nat.add(d,e),s),full) : {Nat.add(Nat.add(e,q),Nat.add(d,p)) == _ : Nat}
  %half : {Nat.add(Nat.add(e,q),Nat.add(d,p)) == Nat.add(Nat.add(d,e),_) : Nat}
  Equal.trans(Nat,Nat.add(Nat.add(e,q),Nat.add(d,p)),Nat.add(Nat.add(d,p),Nat.add(e,q)),Nat.add(Nat.add(d,e),Nat.add(p,q)),
    N.add_comm(Nat.add(e,q),Nat.add(d,p)),B.zip_sums(d,p,e,q))

def fit(+x: Nat,+u: Nat,+a: C.Chars(),eq: {Nat.add(u,x) == I.width(a) : Nat}) -> N.le(x,I.width(a)):
  %eq : N.le(x,_)
  N.le_add_left(x,u)

def build(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+p: Nat,+q: Nat,+s: Nat,
  old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},+half: {Nat.add(p,q) == s : Nat},
  pre: S.Budget(M.take(a,Nat.add(d,p)),M.take(b,Nat.add(i,p)),Nat.add(d,i)),
  post: S.Budget(M.take(G.rev(a),Nat.add(e,q)),M.take(G.rev(b),Nat.add(j,q)),Nat.add(e,j))) ->
  SplitBudget<a,b,Nat.add(d,p),Nat.add(i,p),Nat.add(d,i),Nat.add(e,j)>:
  +x = Nat.add(d,p)
  +y = Nat.add(i,p)
  +u = Nat.add(e,q)
  +v = Nat.add(j,q)
  +ea = part(I.width(a),d,e,p,q,s,old,half)
  +eb = part(I.width(b),i,j,p,q,s,new,half)
  SplitBudget{fit(x,u,a,ea),fit(y,v,b,eb),pre,Slice.back(a,b,x,y,u,v,Nat.add(e,j),ea,eb,post)}

def back_credit(+s: Nat,+p: Nat,+t: Nat,+hp: N.le(p,s),+ht: N.le(t,s),hit: N.le(Nat.sub(s,t),p)) -> N.le(Nat.sub(s,p),t):
  +x = Nat.sub(s,t)
  +y = Nat.sub(s,p)
  +sum = P.add_sub(p,s,hp)
  +sys = P.add_sub(t,s,ht)
  +cover = N.add_le_add_right(x,p,t,hit)
  V.cancel_le(p,y,t,(%Equal.sym(Nat,Nat.add(p,y),s,sum) : N.le(_,Nat.add(p,t));
    %N.add_comm(t,p) : N.le(s,_); %sys : N.le(_,Nat.add(t,p));
    %N.add_comm(x,t) : N.le(_,Nat.add(t,p)); %N.add_comm(p,t) : N.le(Nat.add(x,t),_); cover))

def seed_le(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+f: Nat) -> N.le(Odd.seed(a,b,f,d,i),Odd.end(a,b,f,d,i)):
  +env : M.Inputs = M.Inputs{a,b}
  +x = Odd.seed(a,b,f,d,i)
  %F.stop(~M.Inputs,~M.probe,env,f,d,i) : N.le(x,_)
  R.reach_ge(~F.At<M.Inputs>,~F.at(~M.Inputs,~M.probe),F.At{env,d,i},f,x)

def even(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  meet: N.le(s,Nat.add(Odd.end(a,b,I.width(a),d,i),Odd.end(G.rev(a),G.rev(b),I.width(a),e,j))),
  +inside: N.le(Odd.end(G.rev(a),G.rev(b),I.width(a),e,j),s),
  ha: N.le(Nat.add(d,Odd.end(a,b,I.width(a),d,i)),I.width(a)),hb: N.le(Nat.add(i,Odd.end(a,b,I.width(a),d,i)),I.width(b))) ->
  SplitBudget<a,b,Nat.add(d,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),I.width(a),e,j))),Nat.add(i,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),I.width(a),e,j))),Nat.add(d,i),Nat.add(e,j)>:
  +f = I.width(a)
  +r = Odd.end(G.rev(a),G.rev(b),f,e,j)
  +t = Odd.end(a,b,f,d,i)
  +p = Nat.sub(s,r)
  build(a,b,d,i,e,j,p,r,s,old,new,N.sub_add_cancel(s,r,inside),
    Slice.clip(a,b,Nat.add(d,p),Nat.add(i,p),d,i,p,t,Nat.add(d,i),Odd.residual_le(s,r,t,inside,meet),ha,hb,{==},{==},Path.attained(a,b,f,d,i)),
    Path.attained(G.rev(a),G.rev(b),f,e,j))

def odd(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  +old: {I.width(a) == Nat.add(Nat.add(d,e),s) : Nat},+new: {I.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  meet: N.le(s,Nat.add(Odd.end(a,b,I.width(a),d,i),Odd.end(G.rev(a),G.rev(b),I.width(a),e,j))),
  +inside: N.le(Odd.end(G.rev(a),G.rev(b),I.width(a),e,j),s),+hf: N.le(Odd.end(a,b,I.width(a),d,i),s),
  ha: N.le(Nat.add(e,Odd.end(G.rev(a),G.rev(b),I.width(a),e,j)),I.width(G.rev(a))),
  hb: N.le(Nat.add(j,Odd.end(G.rev(a),G.rev(b),I.width(a),e,j)),I.width(G.rev(b)))) ->
  SplitBudget<a,b,Nat.add(d,Odd.seed(a,b,I.width(a),d,i)),Nat.add(i,Odd.seed(a,b,I.width(a),d,i)),Nat.add(d,i),Nat.add(e,j)>:
  +f = I.width(a)
  +p = Odd.seed(a,b,f,d,i)
  +r = Odd.end(G.rev(a),G.rev(b),f,e,j)
  +q = Nat.sub(s,p)
  +hp = N.le_trans(p,Odd.end(a,b,f,d,i),s,seed_le(a,b,d,i,f),hf)
  +hit = Odd.choose(a,b,d,i,e,j,s,Nat.is_lt(p,Nat.sub(s,r)),old,new,meet,inside,{==})
  build(a,b,d,i,e,j,p,q,s,old,new,P.add_sub(p,s,hp),
    Path.replay(d,i,p,a,b,f,Seed.attained(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)),
    Slice.clip(G.rev(a),G.rev(b),Nat.add(e,q),Nat.add(j,q),e,j,q,r,Nat.add(e,j),back_credit(s,p,r,hp,inside,hit),ha,hb,{==},{==},Path.attained(G.rev(a),G.rev(b),f,e,j)))
