import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-frontier-score-proof.bend as Score
import ./myers-index-probe-proof.bend as W
import ./myers-job-window-proof.bend as Job
import ./myers-match-proof.bend as M
import ./myers-meeting-bound-proof.bend as B
import ./myers-optimal-split-proof.bend as Opt
import ./myers-point-optimum-proof.bend as Point
import ./myers-point-progress-proof.bend as Prog
import ./myers-split-point-proof.bend as Pt
import ./myers-split-progress-proof.bend as Interior
import ./myers-split-slice-proof.bend as Slice
import ./myers-trim-proof.bend as Trim
import ./myers-slice-partition-proof.bend as Partition
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def mass(+a: C.Chars(),+b: C.Chars()) -> Nat: Nat.add(W.width(a),W.width(b))

def sum(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat) ->
  {Nat.add(mass(M.take(a,x),M.take(b,y)),mass(M.drop(a,x),M.drop(b,y))) == mass(a,b) : Nat}:
  +l = M.take(a,x)
  +r = M.take(b,y)
  +u = M.drop(a,x)
  +v = M.drop(b,y)
  +s = Nat.add(W.width(l),W.width(u))
  +t = Nat.add(W.width(r),W.width(v))
  +e = Partition.Width(a,l,u,Equal.sym(C.Chars(),Trim.cat(l,u),a,Score.cut(x,a)))
  +f = Partition.Width(b,r,v,Equal.sym(C.Chars(),Trim.cat(r,v),b,Score.cut(y,b)))
  %Equal.sym(Nat,Nat.add(mass(l,r),mass(u,v)),Nat.add(s,t),B.zip_sums(W.width(l),W.width(r),W.width(u),W.width(v))) : {_ == mass(a,b) : Nat}
  %e : {Nat.add(_,t) == mass(a,b) : Nat}
  %f : {Nat.add(W.width(a),_) == mass(a,b) : Nat}
  {==}

def positive_right(+x: Nat,y: Nat,h: N.lt(x,Nat.add(x,y))) -> N.lt(0n,y):
  match y:
    case 0n:
      Empty.absurd(N.lt(0n,0n),N.lt_irrefl(x)((%N.add_zero(x) : N.lt(x,_); h)))
    case 1n+ +k: Prog.nonzero(k)

type Children<-left: C.Chars(),-right: C.Chars(),-a: C.Chars(),-b: C.Chars(),-cap: Nat,-os: U32,-oe: U32,-ns: U32,-ne: U32,-pt: T.Pt> is Data:
  Children{x: Nat,y: Nat,
    front: Job.Segment<left,right,cap,os,Pt.old(pt),ns,Pt.new(pt),M.take(a,x),M.take(b,y)>,
    back: Job.Segment<left,right,cap,Pt.old(pt),oe,Pt.new(pt),ne,M.drop(a,x),M.drop(b,y)>,
    front_pos: N.lt(0n,mass(M.take(a,x),M.take(b,y))),back_pos: N.lt(0n,mass(M.drop(a,x),M.drop(b,y))),
    score: {Nat.add(I.optimal(M.take(a,x),M.take(b,y)),I.optimal(M.drop(a,x),M.drop(b,y))) == I.optimal(a,b) : Nat}}

def children(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+os: U32,+oe: U32,+ns: U32,+ne: U32,+pt: T.Pt,+x: Nat,+y: Nat,
  +ha: N.le(x,W.width(a)),+hb: N.le(y,W.width(b)),
  old: Partition.Cut<left,a,cap,os,oe,Pt.old(pt),x>,new: Partition.Cut<right,b,cap,ns,ne,Pt.new(pt),y>,
  interior: Interior.Interior<Nat.add(x,y),mass(a,b)>,score: {Nat.add(Opt.front(a,b,x,y),Opt.back(a,b,x,y)) == I.optimal(a,b) : Nat}) ->
  Children<left,right,a,b,cap,os,oe,ns,ne,pt>:
  Partition.Cut{al,ar} = old
  Partition.Cut{bl,br} = new
  Interior.Interior{lo,hi} = interior
  +l = mass(M.take(a,x),M.take(b,y))
  +r = mass(M.drop(a,x),M.drop(b,y))
  +ex = Slice.width_take(x,a,ha)
  +ey = Slice.width_take(y,b,hb)
  +low : N.lt(0n,l) = (%Equal.sym(Nat,W.width(M.take(a,x)),x,ex) : N.lt(0n,Nat.add(_,W.width(M.take(b,y))));
    %Equal.sym(Nat,W.width(M.take(b,y)),y,ey) : N.lt(0n,Nat.add(x,_)); lo)
  +upper : N.lt(l,mass(a,b)) = (%Equal.sym(Nat,W.width(M.take(a,x)),x,ex) : N.lt(Nat.add(_,W.width(M.take(b,y))),mass(a,b));
    %Equal.sym(Nat,W.width(M.take(b,y)),y,ey) : N.lt(Nat.add(x,_),mass(a,b)); hi)
  Children{x,y,Job.Segment{al,bl},Job.Segment{ar,br},low,
    positive_right(l,r,(%Equal.sym(Nat,Nat.add(l,r),mass(a,b),sum(a,b,x,y)) : N.lt(l,_); upper)),score}

def exact(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+pt: T.Pt,
  +pow: {cap == L.pow2(32n) : Nat},window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,need: Prog.NonemptyMismatch<a,b>,
  point: Point.Point<a,b,Job.geo(os,oe,ns,ne,off),pt>) -> Children<left,right,a,b,cap,os,oe,ns,ne,pt>:
  Job.Segment{va,vb} = window
  Point.Point{+x,+y,+p,+q,coords,+optimal,total,shape} = point
  Pt.At{ex,ey} = coords
  Opt.Optimal{+ha,+hb,_,_,score} = optimal
  children(left,right,a,b,cap,os,oe,ns,ne,pt,x,y,ha,hb,Partition.at_point(left,a,cap,os,oe,Pt.old(pt),x,va,ex,pow,ha),
    Partition.at_point(right,b,cap,ns,ne,Pt.new(pt),y,vb,ey,pow,hb),Prog.verify(a,b,x,y,p,q,shape,total,optimal,need),score)
