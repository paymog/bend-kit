import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-index-probe-proof.bend as W
import ./myers-job-arrays-proof.bend as Arr
import ./myers-job-stack-proof.bend as Stack
import ./myers-mid-plan-proof.bend as Mid
import ./myers-move-measure-proof.bend as Moves
import ./myers-job-split-proof.bend as Split
import ./myers-job-credit-proof.bend as Credit
import ./myers-job-window-proof.bend as Job
import ./myers-solve-proof.bend as Solve
import ./patch-replay-effect.bend as ListL
import bend-mathlib@0.8.0.0/nat.bend as N

def same(+n: U32) -> Solve.Moves(): List.replicate(T.Move,U32.to_nat(n),T.MSame{})

def prepend(v: T.Ctx<Char> & Solve.Jobs(),+code: Solve.Moves()) -> T.Ctx<Char> & Solve.Jobs():
  (ctx,jobs) = v
  (ctx,T.JEmit{code} <> jobs)

def wraps(v: T.Ctx<Char> & Solve.Jobs(),+p: U32,+s: U32,+tail: Solve.Jobs()) ->
  {T.plan.then(~Char,T.plan.wrap(~Char,v,p,s),tail) == prepend(T.plan.then(~Char,v,T.JEmit{same(p)} <> tail),same(s)) : T.Ctx<Char> & Solve.Jobs()}:
  (ctx,+jobs) = v
  +pre : Solve.Jobs() = [T.JEmit{same(p)}]
  +ls = List.append(&2,T.Job,List.append(&2,T.Job,jobs,pre),tail)
  +rs = List.append(&2,T.Job,jobs,List.append(&2,T.Job,pre,tail))
  Equal.cong(Solve.Jobs(),T.Ctx<Char> & Solve.Jobs(),js => (ctx,T.JEmit{same(s)} <> js),ls,rs,ListL.append_assoc(T.Job,jobs,pre,tail))

def StackSwap(+p: Nat,+n: Nat,+s: Nat,+tail: Nat) ->
  {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == Nat.add(p,Nat.add(n,Nat.add(s,tail))) : Nat}:
  +mid = Nat.add(s,Nat.add(p,Nat.add(n,tail)))
  +mid2 = Nat.add(p,Nat.add(s,Nat.add(n,tail)))
  Equal.trans(Nat,Nat.add(s,Nat.add(n,Nat.add(p,tail))),mid,Nat.add(p,Nat.add(n,Nat.add(s,tail))),
    Equal.cong(Nat,Nat,j => Nat.add(s,j),Nat.add(n,Nat.add(p,tail)),Nat.add(p,Nat.add(n,tail)),Moves.swing(n,p,tail)),
    Equal.trans(Nat,mid,mid2,Nat.add(p,Nat.add(n,Nat.add(s,tail))),Moves.swing(s,p,Nat.add(n,tail)),
      Equal.cong(Nat,Nat,j => Nat.add(p,j),Nat.add(s,Nat.add(n,tail)),Nat.add(n,Nat.add(s,tail)),Moves.swing(s,n,tail))))
def widen(+p: Nat,+n: Nat,+s: Nat,+tail: Nat,+orig: Nat,e: {orig == Nat.add(p,Nat.add(n,s)) : Nat}) ->
  {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == Nat.add(orig,tail) : Nat}:
  %Equal.sym(Nat,orig,Nat.add(p,Nat.add(n,s)),e) : {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == Nat.add(_,tail) : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,Nat.add(n,s)),tail),Nat.add(p,Nat.add(Nat.add(n,s),tail)),N.add_assoc(p,Nat.add(n,s),tail)) : {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == _ : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(n,s),tail),Nat.add(n,Nat.add(s,tail)),N.add_assoc(n,s,tail)) : {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == Nat.add(p,_) : Nat}
  %StackSwap(p,n,s,tail) : {Nat.add(s,Nat.add(n,Nat.add(p,tail))) == _ : Nat}
  {==}

def dimension(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+axis: Stack.Axis,+tail: Stack.Work<left,right,cap>,+work: Stack.Work<left,right,cap>,
  +p: U32,+s: U32,+n: Nat,+original: Nat,
  measure: {Stack.measure(left,right,cap,axis,work) == Nat.add(n,Nat.add(Moves.count(Stack.weights(axis),same(p)),Stack.measure(left,right,cap,axis,tail))) : Nat},
  pre: {Moves.count(Stack.weights(axis),same(p)) == U32.to_nat(p) : Nat},post: {Moves.count(Stack.weights(axis),same(s)) == U32.to_nat(s) : Nat},
  width: {original == Nat.add(U32.to_nat(p),Nat.add(n,U32.to_nat(s))) : Nat}) ->
  {Stack.measure(left,right,cap,axis,Stack.EmitJob{same(s),work}) == Nat.add(original,Stack.measure(left,right,cap,axis,tail)) : Nat}:
  +t = Stack.measure(left,right,cap,axis,tail)
  +mp = Moves.count(Stack.weights(axis),same(p))
  +ms = Moves.count(Stack.weights(axis),same(s))
  +k = Stack.measure(left,right,cap,axis,work)
  %Equal.sym(Nat,ms,U32.to_nat(s),post) : {Nat.add(_,k) == Nat.add(original,t) : Nat}
  %Equal.sym(Nat,k,Nat.add(n,Nat.add(mp,t)),measure) : {Nat.add(U32.to_nat(s),_) == Nat.add(original,t) : Nat}
  %Equal.sym(Nat,mp,U32.to_nat(p),pre) : {Nat.add(U32.to_nat(s),Nat.add(n,Nat.add(_,t))) == Nat.add(original,t) : Nat}
  widen(U32.to_nat(p),n,U32.to_nat(s),t,original,width)

def cost(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+tail: Stack.Work<left,right,cap>,+work: Stack.Work<left,right,cap>,+p: U32,+s: U32,+n: Nat,+original: Nat,
  measure: {Stack.measure(left,right,cap,Stack.Cost{},work) == Nat.add(n,Nat.add(Moves.count(Moves.price(),same(p)),Stack.measure(left,right,cap,Stack.Cost{},tail))) : Nat},
  pre: {Moves.count(Moves.price(),same(p)) == 0n : Nat},post: {Moves.count(Moves.price(),same(s)) == 0n : Nat},score: {n == original : Nat}) ->
  {Stack.measure(left,right,cap,Stack.Cost{},Stack.EmitJob{same(s),work}) == Nat.add(original,Stack.measure(left,right,cap,Stack.Cost{},tail)) : Nat}:
  +t = Stack.measure(left,right,cap,Stack.Cost{},tail)
  +mp = Moves.count(Moves.price(),same(p))
  +ms = Moves.count(Moves.price(),same(s))
  +k = Stack.measure(left,right,cap,Stack.Cost{},work)
  %Equal.sym(Nat,ms,0n,post) : {Nat.add(_,k) == Nat.add(original,t) : Nat}
  %Equal.sym(Nat,k,Nat.add(n,Nat.add(mp,t)),measure) : {_ == Nat.add(original,t) : Nat}
  %Equal.sym(Nat,mp,0n,pre) : {Nat.add(n,Nat.add(_,t)) == Nat.add(original,t) : Nat}
  %score : {Nat.add(n,t) == Nat.add(_,t) : Nat}
  {==}

def finish(+left: C.Chars(),+right: C.Chars(),+a: C.Chars(),+b: C.Chars(),+ma: C.Chars(),+mb: C.Chars(),+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,
  +os: U32,+oe: U32,+ns: U32,+ne: U32,+p: U32,+s: U32,+tail: Stack.Work<left,right,cap>,
  +window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,+positive: N.lt(0n,Split.mass(a,b)),
  +old: {W.width(a) == Nat.add(U32.to_nat(p),Nat.add(W.width(ma),U32.to_nat(s))) : Nat},+new: {W.width(b) == Nat.add(U32.to_nat(p),Nat.add(W.width(mb),U32.to_nat(s))) : Nat},
  score: {I.optimal(ma,mb) == I.optimal(a,b) : Nat},run: T.Ctx<Char> & Solve.Jobs(),
  proof: Mid.Plan<left,right,ma,mb,cap,dl,dr,df,il,ir,Split.mass(a,b),Stack.EmitJob{same(p),tail},run>,
  pre: E.Measure<same(p),U32.to_nat(p),U32.to_nat(p),0n>,post: E.Measure<same(s),U32.to_nat(s),U32.to_nat(s),0n>) ->
  Stack.Update<left,right,cap,dl,dr,df,il,ir,Stack.Segment{os,oe,ns,ne,a,b,window,positive,tail},T.plan.then(~Char,T.plan.wrap(~Char,run,p,s),Stack.jobs(left,right,cap,tail))>:
  Mid.Plan{+ff,+bb,+pending,eq,space,measure} = proof
  Stack.Measures{wa,wb,wc} = measure
  E.Measure{oa,ob,oc} = pre
  E.Measure{sa,sb,sc} = post
  +js = Stack.jobs(left,right,cap,tail)
  -start = T.plan.then(~Char,T.plan.wrap(~Char,run,p,s),js)
  -center = T.plan.then(~Char,run,T.JEmit{same(p)} <> js)
  -last : T.Ctx<Char> & Solve.Jobs() = (Arr.ctx(left,right,dl,dr,df,il,ir,ff,bb),Stack.jobs(left,right,cap,pending))
  +credit = Credit.credit(Split.mass(a,b))
  +t = Stack.credit(left,right,cap,tail)
  +k = Stack.credit(left,right,cap,pending)
  +bounded = N.le_of_succ_le_succ(2n+k,Nat.add(credit,t),
    (%N.add_succ(credit,t) : N.le(3n+k,_); space))
  Stack.Update{ff,bb,Stack.EmitJob{same(s),pending},
    Equal.trans(T.Ctx<Char> & Solve.Jobs(),start,prepend(center,same(s)),prepend(last,same(s)),wraps(run,p,s,js),
      Equal.cong(T.Ctx<Char> & Solve.Jobs(),T.Ctx<Char> & Solve.Jobs(),r => prepend(r,same(s)),center,last,eq)),bounded,
    Stack.Measures{dimension(left,right,cap,Stack.Old{},tail,pending,p,s,W.width(ma),W.width(a),wa,oa,sa,old),
      dimension(left,right,cap,Stack.New{},tail,pending,p,s,W.width(mb),W.width(b),wb,ob,sb,new),
      cost(left,right,cap,tail,pending,p,s,I.optimal(ma,mb),I.optimal(a,b),wc,oc,sc,score)}}
