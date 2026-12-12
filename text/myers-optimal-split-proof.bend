import Base
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-frontier-score-proof.bend as Score
import ./myers-index-probe-proof.bend as L
import ./myers-match-proof.bend as M
import ./myers-reverse-proof.bend as R
import ./myers-selected-split-proof.bend as Select
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import ./myers-split-progress-proof.bend as Progress
import bend-mathlib@0.8.0.0/nat.bend as N

def front(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat) -> Nat: I.optimal(M.take(a,x),M.take(b,y))
def back(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat) -> Nat: I.optimal(M.drop(a,x),M.drop(b,y))

def within(+a: C.Chars(),+b: C.Chars(),+k: Nat,v: S.Budget(a,b,k)) -> N.le(I.optimal(a,b),k):
  match v:
    case Tuple{+j,Tuple{bound,w}}: N.le_trans(I.optimal(a,b),j,k,R.witness_bound(a,b,j,w),bound)

def at_least(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat) -> N.le(I.optimal(a,b),Nat.add(front(a,b,x,y),back(a,b,x,y))):
  +l = M.take(a,x)
  +r = M.take(b,y)
  +u = M.drop(a,x)
  +v = M.drop(b,y)
  +p = front(a,b,x,y)
  +q = back(a,b,x,y)
  %Score.cut(x,a) : N.le(I.optimal(_,b),Nat.add(p,q))
  %Score.cut(y,b) : N.le(I.optimal(Trim.cat(l,u),_),Nat.add(p,q))
  R.witness_bound(Trim.cat(l,u),Trim.cat(r,v),Nat.add(p,q),S.witnesses(l,r,u,v,p,q,I.attained(l,r),I.attained(u,v)))

type Optimal<-a: C.Chars(),-b: C.Chars(),-x: Nat,-y: Nat,-p: Nat,-q: Nat> is Data:
  Optimal{old: N.le(x,L.width(a)),new: N.le(y,L.width(b)),
    left_cost: N.le(front(a,b,x,y),p),right_cost: N.le(back(a,b,x,y),q),
    exact: {Nat.add(front(a,b,x,y),back(a,b,x,y)) == I.optimal(a,b) : Nat}}

def exact(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+p: Nat,+q: Nat,
  below: N.le(Nat.add(p,q),I.optimal(a,b)),v: Select.SplitBudget<a,b,x,y,p,q>) -> Optimal<a,b,x,y,p,q>:
  Select.SplitBudget{old,new,pre,post} = v
  +s = front(a,b,x,y)
  +t = back(a,b,x,y)
  +opt = I.optimal(a,b)
  +fp = within(M.take(a,x),M.take(b,y),p,pre)
  +fq = within(M.drop(a,x),M.drop(b,y),q,post)
  +lim = N.le_trans(Nat.add(s,t),Nat.add(p,q),opt,N.add_le_add(s,t,p,q,fp,fq),below)
  Optimal{old,new,fp,fq,N.le_antisymm(Nat.add(s,t),opt,lim,at_least(a,b,x,y))}

def budget_exact(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+p: Nat,+q: Nat,
  r: Optimal<a,b,x,y,p,q>,h: N.le(Nat.add(p,q),I.optimal(a,b))) -> {Nat.add(p,q) == I.optimal(a,b) : Nat}:
  Optimal{_,_,fp,fq,e} = r
  N.le_antisymm(Nat.add(p,q),I.optimal(a,b),h,(%e : N.le(_,Nat.add(p,q)); N.add_le_add(front(a,b,x,y),back(a,b,x,y),p,q,fp,fq)))

def interior(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,+q: Nat,
  ppos: N.lt(0n,Nat.add(d,i)),qpos: N.lt(0n,q),+bound: N.le(Nat.add(Nat.add(d,i),q),I.optimal(a,b)),
  +p: Optimal<a,b,Nat.add(d,s),Nat.add(i,s),Nat.add(d,i),q>) ->
  Progress.Interior<Nat.add(Nat.add(d,s),Nat.add(i,s)),Nat.add(L.width(a),L.width(b))>:
  Optimal{old,new,pre,_,_} = p
  +x = Nat.add(d,s)
  +y = Nat.add(i,s)
  +k = Nat.add(d,i)
  +f = front(a,b,x,y)
  +whole = I.optimal(a,b)
  +below = N.lt_of_lt_of_le(k,Nat.add(k,q),whole,(%N.add_zero(k) : N.lt(_,Nat.add(k,q)); N.add_lt_add_left(0n,q,k,qpos)),bound)
  Progress.progress(a,b,d,i,s,old,new,ppos,(f,(pre,I.attained(M.take(a,x),M.take(b,y)))),below)
