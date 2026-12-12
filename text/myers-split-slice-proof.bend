import Base
import ./myers-clip-proof.bend as C
import ./myers-diagonal-clip-proof.bend as Clip
import ./myers-frontier-score-proof.bend as Score
import ./myers-index-probe-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-path-script-proof.bend as P
import ./myers-reverse-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as Z
import bend-mathlib@0.8.0.0/list.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def drop_width(n: Nat,a: C.Chars()) -> {I.width(M.drop(a,n)) == Nat.sub(I.width(a),n) : Nat}:
  match n a:
    case 0n Nil{}: {==}
    case 0n Con{+x,+t}: %Z.sub_zero(I.width(x <> t)) : {I.width(x <> t) == _ : Nat}; {==}
    case 1n+_ Nil{}: {==}
    case 1n+ +j Con{_,+t}: drop_width(j,t)

def width_take(n: Nat,a: C.Chars(),fit: N.le(n,I.width(a))) -> {I.width(M.take(a,n)) == n : Nat}:
  match n a:
    case 0n _: %Equal.sym(C.Chars(),M.take(a,0n),Nil{},M.take_zero(a)) : {I.width(_) == 0n : Nat}; {==}
    case 1n+ +j Nil{}: Empty.absurd({0n == 1n+j : Nat},Z.ft(fit))
    case 1n+ +j Con{_,+t}: Equal.cong(Nat,Nat,w => 1n+w,I.width(M.take(t,j)),j,width_take(j,t,N.le_of_succ_le_succ(j,I.width(t),fit)))

def width_extra(+a: C.Chars(),+x: Nat,+d: Nat,+fit: N.le(Nat.add(x,d),I.width(a))) -> {I.width(M.take(M.drop(a,x),d)) == d : Nat}:
  +n = I.width(a)
  +x_le = N.le_trans(x,Nat.add(x,d),n,N.le_add_right(x,d),fit)
  +sub = Nat.sub(n,x)
  +within = V.cancel_le(x,d,sub,(%Equal.sym(Nat,Nat.add(x,sub),n,Z.add_sub(x,n,x_le)) : N.le(Nat.add(x,d),_); fit))
  width_take(d,M.drop(a,x),(%Equal.sym(Nat,I.width(M.drop(a,x)),sub,drop_width(x,a)) : N.le(d,_); within))

def clip(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+d: Nat,+i: Nat,+s: Nat,+t: Nat,+budget: Nat,
  +small: N.le(s,t),left: N.le(Nat.add(d,t),I.width(a)),right: N.le(Nat.add(i,t),I.width(b)),
  hx: {x == Nat.add(d,s) : Nat},hy: {y == Nat.add(i,s) : Nat},w: S.Budget(M.take(a,Nat.add(d,t)),M.take(b,Nat.add(i,t)),budget)) ->
  S.Budget(M.take(a,x),M.take(b,y),budget):
  +n = Nat.sub(t,s)
  +u = Nat.add(d,t)
  +v = Nat.add(i,t)
  +px = Nat.add(d,s)
  +py = Nat.add(i,s)
  +q = Z.add_sub(s,t,small)
  +old_sum : {Nat.add(px,n) == u : Nat} = (
    %Equal.sym(Nat,Nat.add(px,n),Nat.add(d,Nat.add(s,n)),N.add_assoc(d,s,n)) : {_ == u : Nat};
    %Equal.sym(Nat,Nat.add(s,n),t,q) : {Nat.add(d,_) == u : Nat}; {==})
  +new_sum : {Nat.add(py,n) == v : Nat} = (
    %Equal.sym(Nat,Nat.add(py,n),Nat.add(i,Nat.add(s,n)),N.add_assoc(i,s,n)) : {_ == v : Nat};
    %Equal.sym(Nat,Nat.add(s,n),t,q) : {Nat.add(i,_) == v : Nat}; {==})
  +p = M.take(M.drop(a,px),n)
  +r = M.take(M.drop(b,py),n)
  +pe = width_extra(a,px,n,(%Equal.sym(Nat,Nat.add(px,n),u,old_sum) : N.le(_,I.width(a)); left))
  +re = width_extra(b,py,n,(%Equal.sym(Nat,Nat.add(py,n),v,new_sum) : N.le(_,I.width(b)); right))
  %Equal.sym(Nat,x,px,hx) : S.Budget(M.take(a,_),M.take(b,y),budget)
  %Equal.sym(Nat,y,py,hy) : S.Budget(M.take(a,px),M.take(b,_),budget)
  Clip.head(M.take(a,px),M.take(b,py),p,r,budget,Equal.trans(Nat,I.width(p),n,I.width(r),pe,Equal.sym(Nat,I.width(r),n,re)),
    (%Equal.sym(C.Chars(),Trim.cat(M.take(a,px),p),M.take(a,Nat.add(px,n)),P.take_cat(px,n,a)) : S.Budget(_,Trim.cat(M.take(b,py),r),budget);
     %Equal.sym(C.Chars(),Trim.cat(M.take(b,py),r),M.take(b,Nat.add(py,n)),P.take_cat(py,n,b)) : S.Budget(M.take(a,Nat.add(px,n)),_,budget);
     %Equal.sym(Nat,Nat.add(px,n),u,old_sum) : S.Budget(M.take(a,_),M.take(b,Nat.add(py,n)),budget);
     %Equal.sym(Nat,Nat.add(py,n),v,new_sum) : S.Budget(M.take(a,u),M.take(b,_),budget); w))

def flip_split(+a: C.Chars(),+k: Nat) -> {Trim.cat(G.rev(M.drop(G.rev(a),k)),G.rev(M.take(G.rev(a),k))) == a : C.Chars()}:
  +p = M.take(G.rev(a),k)
  +q = M.drop(G.rev(a),k)
  %R.reverse_cat(p,q) : {_ == a : C.Chars()}
  %Equal.sym(C.Chars(),Trim.cat(p,q),G.rev(a),Score.cut(k,G.rev(a))) : {G.rev(_) == a : C.Chars()}
  L.reverse_reverse(&2,Char,a)

def flip_size(+a: C.Chars(),+k: Nat,+x: Nat,e: {Nat.add(k,x) == I.width(a) : Nat}) ->
  {I.width(G.rev(M.drop(G.rev(a),k))) == x : Nat}:
  +q = M.drop(G.rev(a),k)
  %Equal.sym(Nat,I.width(G.rev(q)),I.width(q),G.rev_width(q)) : {_ == x : Nat}
  %Equal.sym(Nat,I.width(q),Nat.sub(I.width(G.rev(a)),k),drop_width(k,G.rev(a))) : {_ == x : Nat}
  %Equal.sym(Nat,I.width(G.rev(a)),I.width(a),G.rev_width(a)) : {Nat.sub(_,k) == x : Nat}
  %e : {Nat.sub(_,k) == x : Nat}
  N.add_sub_cancel_left(k,x)

def suffix(+a: C.Chars(),+x: Nat,+k: Nat,e: {Nat.add(k,x) == I.width(a) : Nat}) -> {G.rev(M.take(G.rev(a),k)) == M.drop(a,x) : C.Chars()}:
  +p = G.rev(M.drop(G.rev(a),k))
  +q = G.rev(M.take(G.rev(a),k))
  %flip_size(a,k,x,e) : {q == M.drop(a,_) : C.Chars()}
  Equal.sym(C.Chars(),M.drop(a,I.width(p)),q,Trim.endpoint(p,q,M.drop(a,I.width(p)),a,{==},Equal.sym(C.Chars(),Trim.cat(p,q),a,flip_split(a,k))))

def back(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+u: Nat,+v: Nat,+k: Nat,
  ea: {Nat.add(u,x) == I.width(a) : Nat},eb: {Nat.add(v,y) == I.width(b) : Nat},w: S.Budget(M.take(G.rev(a),u),M.take(G.rev(b),v),k)) ->
  S.Budget(M.drop(a,x),M.drop(b,y),k):
  %suffix(a,x,u,ea) : S.Budget(_,M.drop(b,y),k)
  %suffix(b,y,v,eb) : S.Budget(G.rev(M.take(G.rev(a),u)),_,k)
  Clip.reverse_budget(M.take(G.rev(a),u),M.take(G.rev(b),v),k,w)
