import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-candidate-hit-proof.bend as Hit
import ./myers-cell-proof.bend as C
import ./myers-clip-proof.bend as Ch
import ./myers-complement-proof.bend as Res
import ./myers-crossing-split-proof.bend as Cross
import ./myers-first-optimal-proof.bend as First
import ./myers-hit-counts-proof.bend as Counts
import ./myers-index-probe-proof.bend as W
import ./myers-mandatory-round-proof.bend as M
import ./myers-odd-split-proof.bend as Odd
import ./myers-optimal-split-proof.bend as Opt
import ./myers-optimum-round-proof.bend as OptRound
import ./myers-opposite-slot-proof.bend as Slot
import ./myers-point-optimum-proof.bend as Pt
import ./myers-round-replay-proof.bend as R
import ./myers-segment-proof.bend as G
import ./myers-sweep-room-proof.bend as Room
import ./myers-window-frontier-proof.bend as Win
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def forward_row_succ(+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+ys: C.Words(),+cap: Nat,+k: Nat,
  +at: {U32.to_nat(r) == 1n+k : Nat},+center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},
  slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),row: M.Prior(left,right,seed,g,r,base,ys)) -> Counts.OppRow<left,right,seed,g,False{},r,ys,cap>:
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  +o = U32.to_nat(T.geo.off(g))
  +prev = OptRound.prev(r,k,at)
  +pos = OptRound.positive(r,k,at)
  +there = M.odd_center(g,r,base,k,center,at,prev)
  +dom = M.fit(g,1n+base,q,there)
  +le = Slot.before(r,Slot.nonzero(Nat.is_le(1n,p),r,{==},pos))
  +room : N.lt(Nat.add(Nat.add(1n+base,q),q),cap) = (
    %there : N.lt(Nat.add(_,q),cap);
    N.lt_of_le_of_lt(Nat.add(o,q),Nat.add(o,p),cap,N.add_le_add_left(q,p,o,le),(%Equal.sym(Nat,o,Nat.add(base,p),center) : N.lt(Nat.add(_,p),cap); M.edge(base,p,cap,slots))))
  Counts.OppRow{1n+base,there,room,dom,
    (%Equal.sym(Nat,q,k,prev) : Hit.Entries(left,right,seed,True{},g,ys,1n+base,_); %at : M.SeedReady(left,right,seed,g,base,ys,_); row)}

def forward_row(n: Nat,+left: Ch.Chars(),+right: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+base: Nat,+ys: C.Words(),+cap: Nat,
  +at: {U32.to_nat(r) == n : Nat},pos: {U32.is_ne(r,0) == True{} : Bool},center: {U32.to_nat(T.geo.off(g)) == Nat.add(base,U32.to_nat(r)) : Nat},
  slots: N.lt(1n+Nat.add(Nat.add(base,U32.to_nat(r)),U32.to_nat(r)),cap),row: M.Prior(left,right,seed,g,r,base,ys)) -> Counts.OppRow<left,right,seed,g,False{},r,ys,cap>:
  match n:
    case 0n:
      +h = L.u32_to_nat_inj(r,0,at)
      +bad : {False{} == True{} : Bool} = (%h : {U32.is_ne(_,0) == True{} : Bool}; pos)
      Empty.absurd(Counts.OppRow<left,right,seed,g,False{},r,ys,cap>,P.ft(bad))
    case 1n+ +k: forward_row_succ(left,right,seed,g,r,base,ys,cap,k,at,center,slots,row)

def budget(+a: Ch.Chars(),+b: Ch.Chars(),+rev: Bool,+r: U32,+d: Nat,+i: Nat,+e: Nat,+j: Nat,
  main: {Nat.add(d,i) == U32.to_nat(r) : Nat},opp: {U32.to_nat(Slot.radius(rev,r)) == Nat.add(e,j) : Nat},
  h: First.Price(a,b,rev,r)) -> N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),I.optimal(a,b)):
  %Equal.sym(Nat,Nat.add(d,i),U32.to_nat(r),main) : N.le(Nat.add(_,Nat.add(e,j)),I.optimal(a,b))
  %opp : N.le(Nat.add(U32.to_nat(r),_),I.optimal(a,b))
  h

def forward_price_step(+r: U32,+on: {U32.is_ne(r,0) == True{} : Bool}) -> {U32.to_nat(r) == 1n+U32.to_nat(U32.sub(r,1)) : Nat}:
  +p = U32.to_nat(r)
  +q = U32.to_nat(U32.sub(r,1))
  %Equal.sym(Nat,q,Nat.sub(p,1n),OptRound.smaller(r,on)) : {p == 1n+_ : Nat}
  Equal.sym(Nat,1n+Nat.sub(p,1n),p,P.add_sub(1n,p,Slot.nonzero(Nat.is_le(1n,p),r,{==},on)))

def odd_finish(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+pt: T.Pt,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,
  view: Win.SlicePair<g,left,right,a,b,cap>,
  axes: Win.Axes<Hit.start(left,right,seed,False{},g,d,i),U32.sub(Hit.start(left,right,seed,False{},g,d,i),Room.diag(d,i)),d,i,Odd.seed(a,b,W.width(a),d,i),W.width(a)>,
  +below: N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),I.optimal(a,b)),step: {Nat.add(d,i) == 1n+Nat.add(e,j) : Nat},cover: Cross.Cross(a,b,d,i,e,j),residual: Res.Counts<W.width(a),W.width(b),Nat.add(d,e),Nat.add(i,j)>,
  h: {T.at.point(False{},g,Room.diag(d,i),Meet.end(left,right,seed,g,False{},d,i),Hit.start(left,right,seed,False{},g,d,i)) == Some{pt} : Maybe<&2,T.Pt>}) -> Pt.Point<a,b,g,pt>:
  Res.Residual{+s,+na,+nb} = residual
  +u = Odd.seed(a,b,W.width(a),d,i)
  +cost = Opt.exact(a,b,Nat.add(d,u),Nat.add(i,u),Nat.add(d,i),Nat.add(e,j),below,
    Cross.odd(a,b,d,i,e,j,s,na,nb,cover,Cross.inside(a,b,d,i,e,j,s,na,nb,below)))
  Pt.in_front(left,right,a,b,seed,g,pt,d,i,Nat.add(d,i),Nat.add(e,j),cap,view,axes,cost,below,{==},step,h)

def odd_cross(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+pt: T.Pt,+d: Nat,+i: Nat,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,+main: {Nat.add(d,i) == U32.to_nat(r) : Nat},price: First.Price(a,b,False{},r),gap: {U32.to_nat(r) == 1n+U32.to_nat(U32.sub(r,1)) : Nat},
  crossing: Counts.Crossing<left,right,a,b,seed,g,False{},r,d,i,pt>) -> Pt.Point<a,b,g,pt>:
  Meet.Space{+view,_,_,_} = geom
  Counts.Crossing{+e,+j,+op,diag,cover,hit,front,_} = crossing
  Hit.Counts{hd,hi,_,_} = front
  +below = budget(a,b,False{},r,d,i,e,j,main,op,price)
  +u = U32.to_nat(r)
  +v = U32.to_nat(U32.sub(r,1))
  +step = Equal.trans(Nat,Nat.add(d,i),u,1n+Nat.add(e,j),main,Equal.trans(Nat,u,1n+v,1n+Nat.add(e,j),gap,Equal.cong(Nat,Nat,z => 1n+z,v,Nat.add(e,j),op)))
  odd_finish(left,right,a,b,seed,g,pt,d,i,e,j,cap,view,Win.seed(g,False{},left,right,a,b,seed,cap,d,i,view,hd,hi),below,step,cover,
    Res.residual(W.width(a),W.width(b),Nat.add(d,e),Nat.add(i,j),diag,Cross.residual_bound(W.width(a),W.width(b),d,i,e,j,I.optimal(a,b),below,OptRound.limit(a,b))),hit)

def even_with_inside(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+pt: T.Pt,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,+s: Nat,
  view: Win.SlicePair<g,left,right,a,b,cap>,axes: Meet.Axes(g,left,right,a,b,seed,True{},e,j),
  +below: N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),I.optimal(a,b)),same: {Nat.add(d,i) == Nat.add(e,j) : Nat},cover: Cross.Cross(a,b,d,i,e,j),
  +na: {W.width(a) == Nat.add(Nat.add(d,e),s) : Nat},+nb: {W.width(b) == Nat.add(Nat.add(i,j),s) : Nat},+inside: Cross.Inside<a,b,d,i,e,j,s>,
  h: {T.at.point(True{},g,Room.diag(e,j),Meet.end(left,right,seed,g,True{},e,j),Hit.start(left,right,seed,True{},g,e,j)) == Some{pt} : Maybe<&2,T.Pt>}) -> Pt.Point<a,b,g,pt>:
  +u = Odd.end(G.rev(a),G.rev(b),W.width(a),e,j)
  +v = Nat.sub(s,u)
  +p = Nat.add(d,i)
  +q = Nat.add(e,j)
  +cost = Opt.exact(a,b,Nat.add(d,v),Nat.add(i,v),p,q,below,Cross.even(a,b,d,i,e,j,s,na,nb,cover,inside))
  Pt.in_back(left,right,a,b,seed,g,pt,d,i,e,j,s,p,q,cap,view,axes,inside,na,nb,cost,below,{==},same,h)

def even_finish(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+pt: T.Pt,+d: Nat,+i: Nat,+e: Nat,+j: Nat,+cap: Nat,
  view: Win.SlicePair<g,left,right,a,b,cap>,axes: Meet.Axes(g,left,right,a,b,seed,True{},e,j),
  +below: N.le(Nat.add(Nat.add(d,i),Nat.add(e,j)),I.optimal(a,b)),same: {Nat.add(d,i) == Nat.add(e,j) : Nat},cover: Cross.Cross(a,b,d,i,e,j),residual: Res.Counts<W.width(a),W.width(b),Nat.add(d,e),Nat.add(i,j)>,
  h: {T.at.point(True{},g,Room.diag(e,j),Meet.end(left,right,seed,g,True{},e,j),Hit.start(left,right,seed,True{},g,e,j)) == Some{pt} : Maybe<&2,T.Pt>}) -> Pt.Point<a,b,g,pt>:
  Res.Residual{+s,+na,+nb} = residual
  even_with_inside(left,right,a,b,seed,g,pt,d,i,e,j,cap,s,view,axes,below,same,cover,na,nb,Cross.inside(a,b,d,i,e,j,s,na,nb,below),h)

def even_cross(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+r: U32,+pt: T.Pt,+e: Nat,+j: Nat,+cap: Nat,
  geom: Meet.Space<g,left,right,a,b,cap>,+main: {Nat.add(e,j) == U32.to_nat(r) : Nat},price: First.Price(a,b,True{},r),
  crossing: Counts.Crossing<left,right,a,b,seed,g,True{},r,e,j,pt>) -> Pt.Point<a,b,g,pt>:
  Meet.Space{+view,_,_,_} = geom
  Counts.Crossing{+d,+i,+op,diag,cover,hit,reverse,_} = crossing
  Hit.Counts{he,hj,_,_} = reverse
  +p = Nat.add(d,i)
  +q = Nat.add(e,j)
  +x = Meet.old_end(a,b,False{},d,i)
  +y = Meet.old_end(a,b,True{},e,j)
  +below : N.le(Nat.add(p,q),I.optimal(a,b)) = (%N.add_comm(q,p) : N.le(_,I.optimal(a,b)); budget(a,b,True{},r,e,j,d,i,main,op,price))
  +cov : Cross.Cross(a,b,d,i,e,j) = (%N.add_comm(y,x) : N.le(W.width(a),_); cover)
  +u = U32.to_nat(r)
  +same = Equal.sym(Nat,q,p,Equal.trans(Nat,q,u,p,main,op))
  even_finish(left,right,a,b,seed,g,pt,d,i,e,j,cap,view,Win.best(g,True{},left,right,a,b,seed,cap,e,j,view,he,hj),below,same,cov,
    Res.residual(W.width(a),W.width(b),Nat.add(d,e),Nat.add(i,j),Cross.align_reverse(a,b,d,i,e,j,diag),
      Cross.residual_bound(W.width(a),W.width(b),d,i,e,j,I.optimal(a,b),below,OptRound.limit(a,b))),hit)

type Split<-a: Ch.Chars(),-b: Ch.Chars(),-g: T.Geo,-out: R.State> is Data:
  Split{p: T.Pt,front: C.Words(),back: C.Words(),point: Pt.Point<a,b,g,p>,exact: {out == R.State{front,back,Some{p}} : R.State}}

def exact(+left: Ch.Chars(),+right: Ch.Chars(),+a: Ch.Chars(),+b: Ch.Chars(),+seed: Char,+g: T.Geo,+cap: Nat,+out: R.State,
  +geom: Meet.Space<g,left,right,a,b,cap>,landing: First.Landing<left,right,a,b,seed,g,cap,out>) -> Split<a,b,g,out>:
  match landing:
    case First.Forward{+r,+base,+ys,+f,+pt,+d,+i,+sum,+h,+center,slots,row,price,eq}:
      +fit = M.fit(g,base,U32.to_nat(r),center)
      +pos = Hit.forward_hit_nonzero(g,r,ys,left,right,seed,d,i,pt,h)
      +prior = forward_row(U32.to_nat(r),left,right,seed,g,r,base,ys,cap,{==},pos,center,slots,row)
      Split{pt,f,ys,odd_cross(left,right,a,b,seed,g,r,pt,d,i,cap,geom,sum,price,forward_price_step(r,pos),
        Counts.cross(left,right,a,b,seed,g,False{},r,ys,d,i,pt,cap,geom,fit,Equal.sym(Nat,Nat.add(d,i),U32.to_nat(r),sum),prior,h)),eq}
    case First.Reverse{+r,+base,+ys,+b0,+pt,+e,+j,+sum,h,+center,slots,row,price,eq}:
      +fit = M.fit(g,base,U32.to_nat(r),center)
      +prior : Counts.OppRow<left,right,seed,g,True{},r,ys,cap> = Counts.OppRow{base,center,M.edge(base,U32.to_nat(r),cap,slots),fit,row}
      Split{pt,ys,b0,even_cross(left,right,a,b,seed,g,r,pt,e,j,cap,geom,sum,price,
        Counts.cross(left,right,a,b,seed,g,True{},r,ys,e,j,pt,cap,geom,fit,Equal.sym(Nat,Nat.add(e,j),U32.to_nat(r),sum),prior,h)),eq}
