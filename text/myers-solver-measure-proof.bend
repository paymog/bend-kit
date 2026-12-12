import Base
import ./text.bend as T
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-job-arrays-proof.bend as Arr
import ./myers-job-credit-proof.bend as Credit
import ./myers-job-split-proof.bend as Split
import ./myers-job-stack-proof.bend as Stack
import ./myers-move-measure-proof.bend as M
import ./myers-point-progress-proof.bend as Prog
import ./myers-solve-proof.bend as Solve
import bend-mathlib@0.8.0.0/nat.bend as N

def Out(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+work: Stack.Work<left,right,cap>,+acc: M.Moves(),+out: M.Moves()) -> Data:
  E.Measure<out,Nat.add(Stack.measure(left,right,cap,Stack.Old{},work),M.count(M.old(),acc)),
    Nat.add(Stack.measure(left,right,cap,Stack.New{},work),M.count(M.new(),acc)),
    Nat.add(Stack.measure(left,right,cap,Stack.Cost{},work),M.count(M.price(),acc))>

def emit_eq(+w: M.Weights,+out: M.Moves(),+code: M.Moves(),+acc: M.Moves(),+tail: Nat,
  e: {M.count(w,out) == Nat.add(tail,M.count(w,Solve.append(code,acc))) : Nat}) ->
  {M.count(w,out) == Nat.add(Nat.add(M.count(w,code),tail),M.count(w,acc)) : Nat}:
  +c = M.count(w,code)
  +a = M.count(w,acc)
  %Equal.sym(Nat,Nat.add(Nat.add(c,tail),a),Nat.add(c,Nat.add(tail,a)),N.add_assoc(c,tail,a)) : {M.count(w,out) == _ : Nat}
  %M.swing(tail,c,a) : {M.count(w,out) == _ : Nat}
  %M.append(w,code,acc) : {M.count(w,out) == Nat.add(tail,_) : Nat}
  e

def emitted(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+tail: Stack.Work<left,right,cap>,+code: M.Moves(),+acc: M.Moves(),+out: M.Moves(),
  proof: Out(left,right,cap,tail,Solve.append(code,acc),out)) -> Out(left,right,cap,Stack.EmitJob{code,tail},acc,out):
  E.Measure{a,b,c} = proof
  E.Measure{emit_eq(M.old(),out,code,acc,Stack.measure(left,right,cap,Stack.Old{},tail),a),
    emit_eq(M.new(),out,code,acc,Stack.measure(left,right,cap,Stack.New{},tail),b),emit_eq(M.price(),out,code,acc,Stack.measure(left,right,cap,Stack.Cost{},tail),c)}

def measured(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+before: Stack.Work<left,right,cap>,+after: Stack.Work<left,right,cap>,+acc: M.Moves(),+out: M.Moves(),
  e: Stack.Measures<left,right,cap,after,Stack.measure(left,right,cap,Stack.Old{},before),Stack.measure(left,right,cap,Stack.New{},before),Stack.measure(left,right,cap,Stack.Cost{},before)>,
  proof: Out(left,right,cap,after,acc,out)) -> Out(left,right,cap,before,acc,out):
  Stack.Measures{ea,eb,ec} = e
  %ea : E.Measure<out,Nat.add(_,M.count(M.old(),acc)),Nat.add(Stack.measure(left,right,cap,Stack.New{},before),M.count(M.new(),acc)),Nat.add(Stack.measure(left,right,cap,Stack.Cost{},before),M.count(M.price(),acc))>
  %eb : E.Measure<out,Nat.add(Stack.measure(left,right,cap,Stack.Old{},after),M.count(M.old(),acc)),Nat.add(_,M.count(M.new(),acc)),Nat.add(Stack.measure(left,right,cap,Stack.Cost{},before),M.count(M.price(),acc))>
  %ec : E.Measure<out,Nat.add(Stack.measure(left,right,cap,Stack.Old{},after),M.count(M.old(),acc)),Nat.add(Stack.measure(left,right,cap,Stack.New{},after),M.count(M.new(),acc)),Nat.add(_,M.count(M.price(),acc))>
  proof

def advanced(+left: C.Chars(),+right: C.Chars(),+cap: Nat,+off: U32,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+fuel: Nat,+before: Stack.Work<left,right,cap>,+acc: M.Moves(),
  -run: T.Ctx<Char> & Solve.Jobs(),fit: N.le(Stack.credit(left,right,cap,before),1n+fuel),upd: Stack.Update<left,right,cap,dl,dr,df,il,ir,before,run>,
  recur: @+vf: Cell.Words() -> @+vb: Cell.Words() -> @+work: Stack.Work<left,right,cap> -> N.le(Stack.credit(left,right,cap,work),fuel) ->
    Out(left,right,cap,work,acc,T.solve(~Char,~Char.is_eq,fuel,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Stack.jobs(left,right,cap,work)),off,acc))) ->
  Out(left,right,cap,before,acc,T.solve(~Char,~Char.is_eq,fuel,run,off,acc)):
  Stack.Update{+vf,+vb,+pending,eq,remain,measure} = upd
  -next : T.Ctx<Char> & Solve.Jobs() = (Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Stack.jobs(left,right,cap,pending))
  %Equal.sym(T.Ctx<Char> & Solve.Jobs(),run,next,eq) : Out(left,right,cap,before,acc,T.solve(~Char,~Char.is_eq,fuel,_,off,acc))
  measured(left,right,cap,before,pending,acc,T.solve(~Char,~Char.is_eq,fuel,next,off,acc),measure,
    recur(vf,vb,pending,Stack.add_fit(Stack.credit(left,right,cap,pending),Stack.credit(left,right,cap,before),fuel,remain,fit)))

def exec(~expand: Stack.Expand(),+left: C.Chars(),+right: C.Chars(),+cap: Nat,+off: U32,+dl: Nat,+dr: Nat,+df: Nat,+il: Char,+ir: Char,+vf: Cell.Words(),+vb: Cell.Words(),
  +layout: Arr.Layout<left,right,off,cap,dl,dr,df>,fuel: Nat,+work: Stack.Work<left,right,cap>,+acc: M.Moves(),fit: N.le(Stack.credit(left,right,cap,work),fuel)) ->
  Out(left,right,cap,work,acc,T.solve(~Char,~Char.is_eq,fuel,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Stack.jobs(left,right,cap,work)),off,acc)):
  match fuel work:
    case 0n Stack.NoJobs{}: E.Measure{{==},{==},{==}}
    case 1n+_ Stack.NoJobs{}: E.Measure{{==},{==},{==}}
    case 0n Stack.EmitJob{+code,+tail}:
      +n = Stack.credit(left,right,cap,tail)
      Empty.absurd(Out(left,right,cap,Stack.EmitJob{code,tail},acc,acc),N.lt_irrefl(0n)(N.lt_of_lt_of_le(0n,1n+n,0n,Prog.nonzero(n),fit)))
    case 0n Stack.Segment{+os,+oe,+ns,+ne,+a,+b,+win,+pos,+tail}:
      +x = Credit.credit(Split.mass(a,b))
      +n = Stack.credit(left,right,cap,tail)
      +lo = N.le_trans(4n,x,Nat.add(x,n),Credit.leaf(Split.mass(a,b),pos),N.le_add_right(x,n))
      Empty.absurd(Out(left,right,cap,Stack.Segment{os,oe,ns,ne,a,b,win,pos,tail},acc,acc),N.lt_irrefl(0n)(N.lt_of_lt_of_le(0n,4n,0n,{==},N.le_trans(4n,Nat.add(x,n),0n,lo,fit))))
    case 1n+ +f Stack.EmitJob{+code,+tail}:
      +n = Stack.credit(left,right,cap,tail)
      +acc0 = Solve.append(code,acc)
      emitted(left,right,cap,tail,code,acc,T.solve(~Char,~Char.is_eq,f,(Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),Stack.jobs(left,right,cap,tail)),off,acc0),
        exec(~expand,left,right,cap,off,dl,dr,df,il,ir,vf,vb,layout,f,tail,acc0,N.le_of_succ_le_succ(n,f,fit)))
    case 1n+ +f Stack.Segment{+os,+oe,+ns,+ne,+a,+b,+win,+pos,+tail}:
      -run = T.plan.then(~Char,T.plan(~Char,~Char.is_eq,Arr.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off),Stack.jobs(left,right,cap,tail))
      advanced(left,right,cap,off,dl,dr,df,il,ir,f,Stack.Segment{os,oe,ns,ne,a,b,win,pos,tail},acc,run,fit,
        expand(left,right,a,b,cap,off,dl,dr,df,il,ir,vf,vb,os,oe,ns,ne,tail,win,pos,layout),
        +vv => +bb => +pending => room => exec(~expand,left,right,cap,off,dl,dr,df,il,ir,vv,bb,layout,f,pending,acc,room))
