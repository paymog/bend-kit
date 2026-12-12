import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-frontier-score-proof.bend as Score
import ./myers-match-count-proof.bend as Count
import ./myers-match-proof.bend as M
import ./myers-meeting-bound-proof.bend as B
import ./myers-script-path-proof.bend as Path
import ./myers-trim-proof.bend as Trim
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def mass(+a: C.Chars(),+b: C.Chars(),+s: Nat,w: Count.Counted<a,b,s>) ->
  N.le(Nat.add(I.optimal(a,b),Nat.double(s)),Nat.add(Trim.size(a),Trim.size(b))):
  Count.Counted{+es,+ea,+eb,aligned,cnt} = w
  +price = I.price(es)
  +m = Nat.add(Trim.size(a),Trim.size(b))
  +fits = Trim.pointwise(a,b,es,price,aligned,ea,eb,N.le_refl(price))
  +e : {m == Nat.add(price,Nat.double(s)) : Nat} = (
    %ea : {Nat.add(Trim.size(_),Trim.size(b)) == Nat.add(price,Nat.double(s)) : Nat};
    %eb : {Nat.add(Trim.size(T.before(Char,es)),Trim.size(_)) == Nat.add(price,Nat.double(s)) : Nat};
    %cnt : {Nat.add(Trim.size(T.before(Char,es)),Trim.size(T.after(Char,es))) == Nat.add(price,Nat.double(_)) : Nat}; B.size_budget(es))
  %Equal.sym(Nat,m,Nat.add(price,Nat.double(s)),e) : N.le(Nat.add(I.optimal(a,b),Nat.double(s)),_)
  N.add_le_add_right(I.optimal(a,b),price,Nat.double(s),fits)

def count(+a: C.Chars(),+b: C.Chars(),+s: Nat,+t: Nat,+k: Nat,eq: {Nat.add(Trim.size(a),Trim.size(b)) == Nat.add(k,Nat.double(t)) : Nat},
  below: N.le(k,I.optimal(a,b)),w: Count.Counted<a,b,s>) -> N.le(s,t):
  +lo = Nat.add(k,Nat.double(s))
  +mid = Nat.add(I.optimal(a,b),Nat.double(s))
  +hi = Nat.add(k,Nat.double(t))
  +le : N.le(mid,hi) = (%eq : N.le(mid,_); mass(a,b,s,w))
  P.le_dd(s,t,V.cancel_le(k,Nat.double(s),Nat.double(t),N.le_trans(lo,mid,hi,N.add_le_add_right(k,I.optimal(a,b),Nat.double(s),below),le)))

def budget(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  old: {Trim.size(a) == Nat.add(Nat.add(d,e),s) : Nat},new: {Trim.size(b) == Nat.add(Nat.add(i,j),s) : Nat}) ->
  {Nat.add(Trim.size(a),Trim.size(b)) == Nat.add(Nat.add(Nat.add(d,e),Nat.add(i,j)),Nat.double(s)) : Nat}:
  +dx = Nat.add(d,e)
  +ix = Nat.add(i,j)
  %Equal.sym(Nat,Trim.size(a),Nat.add(dx,s),old) : {Nat.add(_,Trim.size(b)) == Nat.add(Nat.add(dx,ix),Nat.double(s)) : Nat}
  %Equal.sym(Nat,Trim.size(b),Nat.add(ix,s),new) : {Nat.add(Nat.add(dx,s),_) == Nat.add(Nat.add(dx,ix),Nat.double(s)) : Nat}
  %Equal.sym(Nat,Nat.double(s),Nat.add(s,s),P.double_eq_add(s)) : {Nat.add(Nat.add(dx,s),Nat.add(ix,s)) == Nat.add(Nat.add(dx,ix),_) : Nat}
  B.zip_sums(dx,s,ix,s)

def axis(+d: Nat,+s: Nat,+extra: Nat,+t: Nat,+n: Nat,le: N.le(s,t),eq: {n == Nat.add(Nat.add(d,extra),t) : Nat}) -> N.le(Nat.add(d,s),n):
  %Equal.sym(Nat,n,Nat.add(Nat.add(d,extra),t),eq) : N.le(Nat.add(d,s),_)
  N.add_le_add(d,s,Nat.add(d,extra),t,N.le_add_right(d,extra),le)

def fits(+a: C.Chars(),+b: C.Chars(),+f: Nat,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,
  +old: {Trim.size(a) == Nat.add(Nat.add(d,e),s) : Nat},+new: {Trim.size(b) == Nat.add(Nat.add(i,j),s) : Nat},
  lim: N.le(Nat.add(Nat.add(d,e),Nat.add(i,j)),I.optimal(a,b))) ->
  B.Covered<Nat.add(d,F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)),Nat.add(i,F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)),Trim.size(a),Trim.size(b)>:
  +x = F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)
  +k = Nat.add(Nat.add(d,e),Nat.add(i,j))
  +le = count(a,b,x,s,k,budget(a,b,d,i,e,j,s,old,new),lim,Score.attained(a,b,f,d,i))
  B.Covered{axis(d,x,e,s,Trim.size(a),le,old),axis(i,x,j,s,Trim.size(b),le,new)}
