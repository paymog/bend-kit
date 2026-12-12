import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-index-probe-proof.bend as W
import ./myers-job-arrays-proof.bend as Arr
import ./myers-job-credit-proof.bend as Credit
import ./myers-job-empty-proof.bend as EmptySide
import ./myers-frontier-score-proof.bend as Score
import ./myers-slice-partition-proof.bend as Partition
import ./myers-job-split-proof.bend as Split
import ./myers-job-stack-proof.bend as Stack
import ./myers-job-window-proof.bend as Job
import ./myers-match-proof.bend as M
import ./myers-move-measure-proof.bend as Moves
import ./myers-middle-optimum-proof.bend as Middle
import ./myers-point-progress-proof.bend as Prog
import ./myers-solve-proof.bend as Solve
import ./myers-trim-proof.bend as Trim
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./myers-split-point-proof.bend as Pt
import ./myers-split-slice-proof.bend as Slice
import ./myers-window-frontier-proof.bend as Win
import bend-mathlib@0.8.0.0/nat.bend as N

def mid(+left: C.Chars(),+right: C.Chars(),+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32) -> T.Ctx<Char> & Solve.Jobs():
  T.plan.mid(~Char,~Char.is_eq,U32.is_eq(os,oe),U32.is_eq(ns,ne),Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)

type Plan<-left: C.Chars(),-right: C.Chars(),-a: C.Chars(),-b: C.Chars(),-cap: Nat,-dl: Nat,-dr: Nat,-df: Nat,-il: Char,-ir: Char,-mass: Nat,
  -tail: Stack.Work<left,right,cap>,-run: T.Ctx<Char> & Solve.Jobs()> is Type:
  Plan{vf: Cell.Words(),vb: Cell.Words(),pending: Stack.Work<left,right,cap>,
    exact: {T.plan.then(~Char,run,Stack.jobs(left,right,cap,tail)) == (Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Stack.jobs(left,right,cap,pending)) : T.Ctx<Char> & Solve.Jobs()},
    space: N.le(3n+Stack.credit(left,right,cap,pending),Nat.add(Credit.credit(mass),Stack.credit(left,right,cap,tail))),
    measures: Stack.Measures<left,right,cap,pending,Nat.add(W.width(a),Stack.measure(left,right,cap,Stack.Old{},tail)),
      Nat.add(W.width(b),Stack.measure(left,right,cap,Stack.New{},tail)),Nat.add(I.optimal(a,b),Stack.measure(left,right,cap,Stack.Cost{},tail))>}

def leaf(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +mass: Nat,+tail: Stack.Work<left,right,cap>,+d: U32,+i: U32,positive: N.lt(0n,mass),
  stats: E.Measure<T.changes(d,i),W.width(a),W.width(b),I.optimal(a,b)>) ->
  Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),[T.JEmit{T.changes(d,i)}])>:
  E.Measure{ea,eb,ec} = stats
  +c = Stack.credit(left,right,cap,tail)
  +ms = T.changes(d,i)
  Plan{vf,vb,Stack.EmitJob{ms,tail},{==},N.add_le_add_right(4n,Credit.credit(mass),c,Credit.leaf(mass,positive)),
    Stack.Measures{Equal.cong(Nat,Nat,x => Nat.add(x,Stack.measure(left,right,cap,Stack.Old{},tail)),Moves.count(Moves.old(),ms),W.width(a),ea),
      Equal.cong(Nat,Nat,x => Nat.add(x,Stack.measure(left,right,cap,Stack.New{},tail)),Moves.count(Moves.new(),ms),W.width(b),eb),
      Equal.cong(Nat,Nat,x => Nat.add(x,Stack.measure(left,right,cap,Stack.Cost{},tail)),Moves.count(Moves.price(),ms),I.optimal(a,b),ec)}}

def left_on(other: Bool,+left: C.Chars(),+right: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +mass: Nat,+tail: Stack.Work<left,right,cap>,+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,
  proof: Plan<left,right,Nil{},b,cap,dl,dr,df,il,ir,mass,tail,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),[T.JEmit{T.changes(0,U32.sub(ne,ns))}])>) ->
  Plan<left,right,Nil{},b,cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,True{},other,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)>:
  match other:
    case False{}: proof
    case True{}: proof

def leaf_left(+left: C.Chars(),+right: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +mass: Nat,+tail: Stack.Work<left,right,cap>,+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,positive: N.lt(0n,mass),
  window: Job.Segment<left,right,cap,os,oe,ns,ne,Nil{},b>,pow: {cap == L.pow2(32n) : Nat}) -> Plan<left,right,Nil{},b,cap,dl,dr,df,il,ir,mass,tail,mid(left,right,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off)>:
  Job.Segment{sa,sb} = window
  +e = EmptySide.empty(os,oe,cap,left,sa,pow)
  +n = U32.sub(ne,ns)
  %Equal.sym(Bool,U32.is_eq(os,oe),True{},e) : Plan<left,right,Nil{},b,cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,_,U32.is_eq(ns,ne),Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)>
  left_on(U32.is_eq(ns,ne),left,right,b,cap,dl,dr,df,il,ir,vf,vb,mass,tail,os,oe,ns,ne,off,
    leaf(left,right,Nil{},b,cap,dl,dr,df,il,ir,vf,vb,mass,tail,0,n,positive,
      (%Win.width(ns,n,cap,right,b,sb) : E.Measure<T.changes(0,n),0n,_,_>; E.changes(0,n))))

def leaf_right(+left: C.Chars(),+right: C.Chars(),+x: Char,+xs: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +mass: Nat,+tail: Stack.Work<left,right,cap>,+os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,positive: N.lt(0n,mass),
  window: Job.Segment<left,right,cap,os,oe,ns,ne,x <> xs,Nil{}>,pow: {cap == L.pow2(32n) : Nat}) -> Plan<left,right,x <> xs,Nil{},cap,dl,dr,df,il,ir,mass,tail,mid(left,right,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off)>:
  Job.Segment{+sa,sb} = window
  +a : C.Chars() = x <> xs
  +n = U32.sub(oe,os)
  +ea = EmptySide.nonempty(os,oe,cap,left,x,xs,sa)
  +eb = EmptySide.empty(ns,ne,cap,right,sb,pow)
  %Equal.sym(Bool,U32.is_eq(os,oe),False{},ea) : Plan<left,right,a,Nil{},cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,_,U32.is_eq(ns,ne),Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)>
  %Equal.sym(Bool,U32.is_eq(ns,ne),True{},eb) : Plan<left,right,a,Nil{},cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,False{},_,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off)>
  leaf(left,right,a,Nil{},cap,dl,dr,df,il,ir,vf,vb,mass,tail,n,0,positive,
    (%Win.width(os,n,cap,left,a,sa) : E.Measure<T.changes(n,0),_,0n,_>; %N.add_zero(U32.to_nat(n)) : E.Measure<T.changes(n,0),U32.to_nat(n),0n,_>; E.changes(n,0)))

def width_split(+a: C.Chars(),+x: Nat) -> {Nat.add(W.width(M.take(a,x)),W.width(M.drop(a,x))) == W.width(a) : Nat}:
  +ls = M.take(a,x)
  +rs = M.drop(a,x)
  Equal.sym(Nat,W.width(a),Nat.add(W.width(ls),W.width(rs)),Partition.Width(a,ls,rs,Equal.sym(C.Chars(),Trim.cat(ls,rs),a,Score.cut(x,a))))

def fold(+front: Nat,+back: Nat,+tail: Nat,+root: Nat,e: {Nat.add(front,back) == root : Nat}) ->
  {Nat.add(back,Nat.add(front,tail)) == Nat.add(root,tail) : Nat}:
  Equal.trans(Nat,Nat.add(back,Nat.add(front,tail)),Nat.add(front,Nat.add(back,tail)),Nat.add(root,tail),Moves.swing(back,front,tail),
    Equal.trans(Nat,Nat.add(front,Nat.add(back,tail)),Nat.add(Nat.add(front,back),tail),Nat.add(root,tail),
      Equal.sym(Nat,Nat.add(Nat.add(front,back),tail),Nat.add(front,Nat.add(back,tail)),N.add_assoc(front,back,tail)),
      Equal.cong(Nat,Nat,x => Nat.add(x,tail),Nat.add(front,back),root,e)))

def fork(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +os: U32,+oe: U32,+ns: U32,+ne: U32,pt: T.Pt,+mass: Nat,+tail: Stack.Work<left,right,cap>,
  positive: N.lt(0n,mass),fits: N.le(Split.mass(a,b),mass),kids: Split.Children<left,right,a,b,cap,os,oe,ns,ne,pt>) ->
  Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,T.plan.split(~Char,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Some{pt}),os,oe,ns,ne)>:
  T.Pt{+ox,+nx} = pt
  Split.Children{+x,+y,+front,+back,+fp,+bp,es} = kids
  +al = M.take(a,x)
  +bl = M.take(b,y)
  +ar = M.drop(a,x)
  +br = M.drop(b,y)
  +u = Split.mass(al,bl)
  +v = Split.mass(ar,br)
  +cr = Stack.credit(left,right,cap,tail)
  +w : Stack.Work<left,right,cap> = Stack.Segment{ox,oe,nx,ne,ar,br,back,bp,Stack.Segment{os,ox,ns,nx,al,bl,front,fp,tail}}
  +limit = Credit.fork(mass,v,u,positive,bp,fp,(%N.add_comm(u,v) : N.le(_,mass); %Equal.sym(Nat,Nat.add(u,v),Split.mass(a,b),Split.sum(a,b,x,y)) : N.le(_,mass); fits))
  +room : N.le(3n+Stack.credit(left,right,cap,w),Nat.add(Credit.credit(mass),cr)) = (
    %N.add_assoc(Credit.credit(v),Credit.credit(u),cr) : N.le(3n+_,Nat.add(Credit.credit(mass),cr));
    N.add_le_add_right(3n+Nat.add(Credit.credit(v),Credit.credit(u)),Credit.credit(mass),cr,limit))
  Plan{vf,vb,w,{==},room,Stack.Measures{
    fold(W.width(al),W.width(ar),Stack.measure(left,right,cap,Stack.Old{},tail),W.width(a),width_split(a,x)),
    fold(W.width(bl),W.width(br),Stack.measure(left,right,cap,Stack.New{},tail),W.width(b),width_split(b,y)),
    fold(I.optimal(al,bl),I.optimal(ar,br),Stack.measure(left,right,cap,Stack.Cost{},tail),I.optimal(a,b),es)}}

def middle_fork(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+mass: Nat,+tail: Stack.Work<left,right,cap>,
  positive: N.lt(0n,mass),fits: N.le(Split.mass(a,b),mass),pow: {cap == L.pow2(32n) : Nat},window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,
  need: Prog.NonemptyMismatch<a,b>,proof: Middle.Split<a,b,Job.geo(os,oe,ns,ne,off),Arr.old(left,dl,il),Arr.new(right,dr,ir),df,
    T.middle(~Char,~Char.is_eq,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Job.geo(os,oe,ns,ne,off))>) ->
  Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,T.plan.split(~Char,T.middle(~Char,~Char.is_eq,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Job.geo(os,oe,ns,ne,off)),os,oe,ns,ne)>:
  Middle.Split{+pt,+ff,+bb,point,eq} = proof
  +g = Job.geo(os,oe,ns,ne,off)
  -state = Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb)
  -next : T.Ctx<Char> & Maybe<&2,T.Pt> = (Arr.ctx(left,right,dl,dr,df,il,ir,ff,bb),Some{pt})
  %Equal.sym(T.Ctx<Char> & Maybe<&2,T.Pt>,T.middle(~Char,~Char.is_eq,state,g),next,eq) :
    Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,T.plan.split(~Char,_,os,oe,ns,ne)>
  fork(left,right,a,b,cap,dl,dr,df,il,ir,ff,bb,os,oe,ns,ne,pt,mass,tail,positive,fits,
    Split.exact(left,right,a,b,cap,os,oe,ns,ne,off,pt,pow,window,need,point))

def both(+left: C.Chars(),+right: C.Chars(),+x: Char,+xs: C.Chars(),+y: Char,+ys: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+mass: Nat,+tail: Stack.Work<left,right,cap>,
  positive: N.lt(0n,mass),fits: N.le(Split.mass(x <> xs,y <> ys),mass),layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,x <> xs,y <> ys>,different: {Char.is_eq(x,y) == False{} : Bool}) ->
  Plan<left,right,x <> xs,y <> ys,cap,dl,dr,df,il,ir,mass,tail,mid(left,right,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off)>:
  Arr.Layout{Job.Machine{+pow,_,_},_,_,_} = layout
  Job.Segment{+sa,+sb} = window
  +a : C.Chars() = x <> xs
  +b : C.Chars() = y <> ys
  +g = Job.geo(os,oe,ns,ne,off)
  -state = Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb)
  +ea = EmptySide.nonempty(os,oe,cap,left,x,xs,sa)
  +eb = EmptySide.nonempty(ns,ne,cap,right,y,ys,sb)
  %Equal.sym(Bool,U32.is_eq(os,oe),False{},ea) : Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,_,U32.is_eq(ns,ne),state,os,oe,ns,ne,off)>
  %Equal.sym(Bool,U32.is_eq(ns,ne),False{},eb) : Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,T.plan.mid(~Char,~Char.is_eq,False{},_,state,os,oe,ns,ne,off)>
  middle_fork(left,right,a,b,cap,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off,mass,tail,positive,fits,pow,window,
    Prog.Mismatch{Prog.nonzero(W.width(xs)),Prog.nonzero(W.width(ys)),different},Arr.middle(left,right,a,b,g,cap,dl,dr,df,il,ir,vf,vb,layout,sa,sb))

def exact(+left: C.Chars(),+right: C.Chars(),a: C.Chars(),b: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+off: U32,+mass: Nat,+tail: Stack.Work<left,right,cap>,
  positive: N.lt(0n,mass),fits: N.le(Split.mass(a,b),mass),+layout: Arr.Layout<left,right,off,cap,dl,dr,df>,
  window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,different: {M.pair(a,b) == False{} : Bool}) ->
  Plan<left,right,a,b,cap,dl,dr,df,il,ir,mass,tail,mid(left,right,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off)>:
  match a b:
    case Nil{} +u:
      Arr.Layout{Job.Machine{pow,_,_},_,_,_} = layout
      leaf_left(left,right,u,cap,dl,dr,df,il,ir,vf,vb,mass,tail,os,oe,ns,ne,off,positive,window,pow)
    case Con{+x,+xs} Nil{}:
      Arr.Layout{Job.Machine{pow,_,_},_,_,_} = layout
      leaf_right(left,right,x,xs,cap,dl,dr,df,il,ir,vf,vb,mass,tail,os,oe,ns,ne,off,positive,window,pow)
    case Con{+x,+xs} Con{+y,+ys}: both(left,right,x,xs,y,ys,cap,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,off,mass,tail,positive,fits,layout,window,different)
