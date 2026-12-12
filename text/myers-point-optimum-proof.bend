import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-candidate-hit-proof.bend as Hit
import ./myers-clip-proof.bend as C
import ./myers-crossing-split-proof.bend as Cross
import ./myers-frontier-fit-proof.bend as Fit
import ./myers-index-probe-proof.bend as W
import ./myers-meeting-bound-proof.bend as B
import ./myers-odd-split-proof.bend as Odd
import ./myers-optimal-split-proof.bend as Optimal
import ./myers-segment-proof.bend as G
import ./myers-segment-word-proof.bend as Word
import ./myers-split-point-proof.bend as Pt
import ./myers-sweep-room-proof.bend as Room
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def end_room(+base: U32,+count: U32,+cap: Nat,+source: C.Chars(),+part: C.Chars(),s: Word.Slice<base,count,cap,source,part>) ->
  N.lt(Nat.add(U32.to_nat(base),U32.to_nat(count)),cap):
  Word.Slice{pre,_,_,p,q,room} = s
  %Equal.sym(Nat,U32.to_nat(base),W.width(pre),p) : N.lt(Nat.add(_,U32.to_nat(count)),cap)
  %Equal.sym(Nat,U32.to_nat(count),W.width(part),q) : N.lt(Nat.add(W.width(pre),_),cap)
  room

def bounded(+base: U32,+count: U32,+cap: Nat,+source: C.Chars(),+part: C.Chars(),+x: Nat,+s: Word.Slice<base,count,cap,source,part>,h: N.le(x,W.width(part))) ->
  N.lt(Nat.add(U32.to_nat(base),x),cap):
  +n = U32.to_nat(count)
  +b = U32.to_nat(base)
  N.lt_of_le_of_lt(Nat.add(b,x),Nat.add(b,n),cap,N.add_le_add_left(x,n,b,(%Equal.sym(Nat,n,W.width(part),Win.width(base,count,cap,source,part,s)) : N.le(x,_); h)),end_room(base,count,cap,source,part,s))

type Shape<-a: C.Chars(),-b: C.Chars(),-x: Nat,-y: Nat,-p: Nat,-q: Nat> is Data:
  Odd{d: Nat,i: Nat,old: {x == Nat.add(d,Odd.seed(a,b,W.width(a),d,i)) : Nat},new: {y == Nat.add(i,Odd.seed(a,b,W.width(a),d,i)) : Nat},
    front: {p == Nat.add(d,i) : Nat},step: {p == 1n+q : Nat}}
  Even{d: Nat,i: Nat,s: Nat,old: {x == Nat.add(d,s) : Nat},new: {y == Nat.add(i,s) : Nat},front: {p == Nat.add(d,i) : Nat},same: {p == q : Nat}}

type Point<-a: C.Chars(),-b: C.Chars(),-g: T.Geo,-pt: T.Pt> is Data:
  Point{x: Nat,y: Nat,p: Nat,q: Nat,coords: Pt.At<pt,g,x,y>,score: Optimal.Optimal<a,b,x,y,p,q>,total: {Nat.add(p,q) == I.optimal(a,b) : Nat},shape: Shape<a,b,x,y,p,q>}

def pack(+a: C.Chars(),+b: C.Chars(),+g: T.Geo,+pt: T.Pt,+x: Nat,+y: Nat,+p: Nat,+q: Nat,
  point: Pt.At<pt,g,x,y>,+score: Optimal.Optimal<a,b,x,y,p,q>,below: N.le(Nat.add(p,q),I.optimal(a,b)),shape: Shape<a,b,x,y,p,q>) -> Point<a,b,g,pt>:
  Point{x,y,p,q,point,score,Optimal.budget_exact(a,b,x,y,p,q,score,below),shape}

def in_front(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+g: T.Geo,+pt: T.Pt,+d: Nat,+i: Nat,+p: Nat,+q: Nat,+cap: Nat,
  view: Win.SlicePair<g,left,right,a,b,cap>,
  axes: Win.Axes<Hit.start(left,right,seed,False{},g,d,i),U32.sub(Hit.start(left,right,seed,False{},g,d,i),Room.diag(d,i)),d,i,Odd.seed(a,b,W.width(a),d,i),W.width(a)>,
  +score: Optimal.Optimal<a,b,Nat.add(d,Odd.seed(a,b,W.width(a),d,i)),Nat.add(i,Odd.seed(a,b,W.width(a),d,i)),p,q>,
  below: N.le(Nat.add(p,q),I.optimal(a,b)),edits: {p == Nat.add(d,i) : Nat},step: {p == 1n+q : Nat},
  hit: {T.at.point(False{},g,Room.diag(d,i),Meet.end(left,right,seed,g,False{},d,i),Hit.start(left,right,seed,False{},g,d,i)) == Some{pt} : Maybe<&2,T.Pt>}) -> Point<a,b,g,pt>:
  Win.SlicePair{old,new,pow,_} = view
  Win.Axes{ex,ey,_} = axes
  Optimal.Optimal{ha,hb,_,_,_} = score
  +s = Odd.seed(a,b,W.width(a),d,i)
  +x = Nat.add(d,s)
  +y = Nat.add(i,s)
  pack(a,b,g,pt,x,y,p,q,Pt.forward(g,Room.diag(d,i),Meet.end(left,right,seed,g,False{},d,i),Hit.start(left,right,seed,False{},g,d,i),pt,x,y,cap,pow,ex,ey,
    bounded(T.geo.os(g),T.geo.n(g),cap,left,a,x,old,ha),bounded(T.geo.ns(g),T.geo.m(g),cap,right,b,y,new,hb),hit),score,below,Odd{d,i,{==},{==},edits,step})

def remainder(+d: Nat,+e: Nat,+u: Nat,+s: Nat,+n: Nat,eq: {n == Nat.add(Nat.add(d,e),s) : Nat},fit: N.le(u,s)) -> {Nat.sub(n,Nat.add(e,u)) == Nat.add(d,Nat.sub(s,u)) : Nat}:
  +v = Nat.sub(s,u)
  +p : {Nat.add(v,u) == s : Nat} = Equal.trans(Nat,Nat.add(v,u),Nat.add(u,v),s,N.add_comm(v,u),P.add_sub(u,s,fit))
  +t = Nat.add(Nat.add(d,v),Nat.add(e,u))
  +h : {t == n : Nat} = (
    %Equal.sym(Nat,n,Nat.add(Nat.add(d,e),s),eq) : {t == _ : Nat};
    %Equal.sym(Nat,t,Nat.add(Nat.add(d,e),Nat.add(v,u)),B.zip_sums(d,v,e,u)) : {_ == Nat.add(Nat.add(d,e),s) : Nat};
    Equal.cong(Nat,Nat,z => Nat.add(Nat.add(d,e),z),Nat.add(v,u),s,p))
  %h : {Nat.sub(_,Nat.add(e,u)) == Nat.add(d,v) : Nat}
  N.add_sub_cancel(Nat.add(d,v),Nat.add(e,u))

def in_back(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+seed: Char,+g: T.Geo,+pt: T.Pt,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+s: Nat,+p: Nat,+q: Nat,+cap: Nat,
  view: Win.SlicePair<g,left,right,a,b,cap>,axes: Meet.Axes(g,left,right,a,b,seed,True{},e,j),fit: Cross.Inside<a,b,d,i,e,j,s>,
  +old: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},+new: {W.width(b) == Nat.add(Nat.add(i,j),s) : Nat},
  score: Optimal.Optimal<a,b,Nat.add(d,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),W.width(a),e,j))),Nat.add(i,Nat.sub(s,Odd.end(G.rev(a),G.rev(b),W.width(a),e,j))),p,q>,
  below: N.le(Nat.add(p,q),I.optimal(a,b)),edits: {p == Nat.add(d,i) : Nat},same: {p == q : Nat},
  hit: {T.at.point(True{},g,Room.diag(e,j),Meet.end(left,right,seed,g,True{},e,j),Hit.start(left,right,seed,True{},g,e,j)) == Some{pt} : Maybe<&2,T.Pt>}) -> Point<a,b,g,pt>:
  Win.SlicePair{+sa,+sb,pow,_} = view
  Win.Axes{ex,ey,_} = axes
  Cross.Inside{_,+fits} = fit
  +u = Odd.end(G.rev(a),G.rev(b),W.width(a),e,j)
  +n = U32.to_nat(T.geo.n(g))
  +m = U32.to_nat(T.geo.m(g))
  +wn = Win.width(T.geo.os(g),T.geo.n(g),cap,left,a,sa)
  +wm = Win.width(T.geo.ns(g),T.geo.m(g),cap,right,b,sb)
  +nx = Nat.add(e,u)
  +ny = Nat.add(j,u)
  +x = Nat.add(d,Nat.sub(s,u))
  +y = Nat.add(i,Nat.sub(s,u))
  +ea = remainder(d,e,u,s,W.width(a),old,fits)
  +eb = remainder(i,j,u,s,W.width(b),new,fits)
  +ha : N.le(nx,n) = (%Equal.sym(Nat,n,W.width(a),wn) : N.le(nx,_);
    Fit.axis(e,u,d,s,W.width(a),fits,(%N.add_comm(d,e) : {W.width(a) == Nat.add(_,s) : Nat}; old)))
  +hb : N.le(ny,m) = (%Equal.sym(Nat,m,W.width(b),wm) : N.le(ny,_);
    Fit.axis(j,u,i,s,W.width(b),fits,(%N.add_comm(i,j) : {W.width(b) == Nat.add(_,s) : Nat}; new)))
  +coords : Pt.At<pt,g,x,y> = (
    %ea : Pt.At<pt,g,_,y>; %eb : Pt.At<pt,g,Nat.sub(W.width(a),nx),_>;
    %wn : Pt.At<pt,g,Nat.sub(_,nx),Nat.sub(W.width(b),ny)>; %wm : Pt.At<pt,g,Nat.sub(n,nx),Nat.sub(_,ny)>;
    Pt.reverse(g,Room.diag(e,j),Meet.end(left,right,seed,g,True{},e,j),Hit.start(left,right,seed,True{},g,e,j),pt,nx,ny,cap,pow,ex,ey,
      end_room(T.geo.os(g),T.geo.n(g),cap,left,a,sa),end_room(T.geo.ns(g),T.geo.m(g),cap,right,b,sb),ha,hb,hit))
  pack(a,b,g,pt,x,y,p,q,coords,score,below,Even{d,i,Nat.sub(s,u),{==},{==},edits,same})
