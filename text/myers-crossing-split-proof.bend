import Base
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-frontier-fit-proof.bend as Fit
import ./myers-frontier-score-proof.bend as Score
import ./myers-index-probe-proof.bend as W
import ./myers-meeting-bound-proof.bend as B
import ./myers-odd-split-proof.bend as Odd
import ./myers-reverse-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-selected-split-proof.bend as Select
import ../collections/vec-list-model.bend as V
import bend-mathlib@0.8.0.0/nat.bend as N

def Cross(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat) -> Data:
  N.le(W.width(a),Nat.add(Nat.add(d,Odd.end(a,b,W.width(a),d,i)),Nat.add(e,Odd.end(G.rev(a),G.rev(b),W.width(a),e,j))))

def align_reverse(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  diag: {Nat.add(Nat.add(e,d),W.width(b)) == Nat.add(Nat.add(j,i),W.width(a)) : Nat}) ->
  {Nat.add(Nat.add(d,e),W.width(b)) == Nat.add(Nat.add(i,j),W.width(a)) : Nat}:
  %N.add_comm(e,d) : {Nat.add(_,W.width(b)) == Nat.add(Nat.add(i,j),W.width(a)) : Nat}
  %N.add_comm(j,i) : {Nat.add(Nat.add(e,d),W.width(b)) == Nat.add(_,W.width(a)) : Nat}
  diag

def residual_bound(+n: Nat,+m: Nat,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cost: Nat,
  price: N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),cost),mass: N.le(cost,Nat.add(n,m))) -> N.le(Nat.add(Nat.add(d,e),Nat.add(i,j)),Nat.add(n,m)):
  %B.zip_sums(d,i,e,j) : N.le(_,Nat.add(n,m))
  N.le_trans(Nat.add(Nat.add(d,i),Nat.add(e,j)),cost,Nat.add(n,m),price,mass)

def matched(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,+t: Nat,+u: Nat,
  len: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},cover: N.le(W.width(a),Nat.add(Nat.add(d,t),Nat.add(e,u)))) -> N.le(s,Nat.add(t,u)):
  +n = W.width(a)
  +x = Nat.add(d,e)
  +z = Nat.add(t,u)
  V.cancel_le(x,s,z,(%Equal.sym(Nat,Nat.add(x,s),n,Equal.sym(Nat,n,Nat.add(x,s),len)) : N.le(_,Nat.add(x,z));
    %B.zip_sums(d,t,e,u) : N.le(n,_); cover))

type Inside<-a: C.Chars(),-b: C.Chars(),-d: Nat,-i: Nat,-e: Nat,-j: Nat,-s: Nat> is Data:
  Inside{front: N.le(Odd.end(a,b,W.width(a),d,i),s),back: N.le(Odd.end(G.rev(a),G.rev(b),W.width(a),e,j),s)}

def inside(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  old: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {W.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  price: N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),I.optimal(a,b))) -> Inside<a,b,d,i,e,j,s>:
  +n = W.width(a)
  +t = Odd.end(a,b,n,d,i)
  +u = Odd.end(G.rev(a),G.rev(b),n,e,j)
  +k = Nat.add(Nat.add(d,e),Nat.add(i,j))
  +shape = Fit.budget(a,b,d,i,e,j,s,old,new)
  +bound : N.le(k,I.optimal(a,b)) = (%B.zip_sums(d,i,e,j) : N.le(_,I.optimal(a,b)); price)
  +rev_shape : {Nat.add(W.width(G.rev(a)),W.width(G.rev(b))) == Nat.add(k,Nat.double(s)) : Nat} = (
    %Equal.sym(Nat,W.width(G.rev(a)),W.width(a),G.rev_width(a)) : {Nat.add(_,W.width(G.rev(b))) == Nat.add(k,Nat.double(s)) : Nat};
    %Equal.sym(Nat,W.width(G.rev(b)),W.width(b),G.rev_width(b)) : {Nat.add(W.width(a),_) == Nat.add(k,Nat.double(s)) : Nat}; shape)
  +rev_bound : N.le(k,I.optimal(G.rev(a),G.rev(b))) = (%Equal.sym(Nat,I.optimal(G.rev(a),G.rev(b)),I.optimal(a,b),R.reverse_opt(a,b)) : N.le(k,_); bound)
  Inside{Fit.count(a,b,t,s,k,shape,bound,Score.attained(a,b,n,d,i)),Fit.count(G.rev(a),G.rev(b),u,s,k,rev_shape,rev_bound,Score.attained(G.rev(a),G.rev(b),n,e,j))}

# The two sweeps choose different coordinates: the odd forward seed and the
# even reverse endpoint mapped back to the original orientation.
def odd(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  +old: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},+new: {W.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  cover: Cross(a,b,d,i,e,j),fit: Inside<a,b,d,i,e,j,s>) ->
  Select.SplitBudget<a,b,Nat.add(d,Odd.seed(a,b,W.width(a),d,i)),Nat.add(i,Odd.seed(a,b,W.width(a),d,i)),Nat.add(d,i),Nat.add(e,j)>:
  Inside{front,+back} = fit
  +t = Odd.end(a,b,W.width(a),d,i)
  +u = Odd.end(G.rev(a),G.rev(b),W.width(a),e,j)
  +p = matched(a,b,d,i,e,j,s,t,u,old,cover)
  Select.odd(a,b,d,i,e,j,s,old,new,p,back,front,
    (%Equal.sym(Nat,W.width(G.rev(a)),W.width(a),G.rev_width(a)) : N.le(Nat.add(e,u),_); Fit.axis(e,u,d,s,W.width(a),back,(%N.add_comm(d,e) : {W.width(a) == Nat.add(_,s) : Nat}; old))),
    (%Equal.sym(Nat,W.width(G.rev(b)),W.width(b),G.rev_width(b)) : N.le(Nat.add(j,u),_); Fit.axis(j,u,i,s,W.width(b),back,(%N.add_comm(i,j) : {W.width(b) == Nat.add(_,s) : Nat}; new))))

def even(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  +old: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},+new: {W.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  cover: Cross(a,b,d,i,e,j),fit: Inside<a,b,d,i,e,j,s>) ->
  Select.SplitBudget<a,b,Nat.add(d,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),W.width(a),e,j))),Nat.add(i,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),W.width(a),e,j))),Nat.add(d,i),Nat.add(e,j)>:
  Inside{+front,back} = fit
  +t = Odd.end(a,b,W.width(a),d,i)
  +u = Odd.end(G.rev(a),G.rev(b),W.width(a),e,j)
  Select.even(a,b,d,i,e,j,s,old,new,matched(a,b,d,i,e,j,s,t,u,old,cover),back,Fit.axis(d,t,e,s,W.width(a),front,old),Fit.axis(i,t,j,s,W.width(b),front,new))
