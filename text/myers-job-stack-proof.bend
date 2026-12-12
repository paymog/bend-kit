import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-cell-proof.bend as Cell
import ./myers-job-arrays-proof.bend as Arrays
import ./myers-index-probe-proof.bend as W
import ./myers-job-credit-proof.bend as Credit
import ./myers-job-window-proof.bend as Job
import ./myers-job-split-proof.bend as Split
import ./myers-move-measure-proof.bend as M
import ./myers-solve-proof.bend as Solve
import bend-mathlib@0.8.0.0/nat.bend as N

type Work<-left: C.Chars(),-right: C.Chars(),-cap: Nat> is Data:
  NoJobs{}
  EmitJob{code: M.Moves(),tail: Work<left,right,cap>}
  Segment{os: U32,oe: U32,ns: U32,ne: U32,a: C.Chars(),b: C.Chars(),window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b>,
    positive: N.lt(0n,Split.mass(a,b)),tail: Work<left,right,cap>}

def jobs(-left: C.Chars(),-right: C.Chars(),-cap: Nat,work: Work<left,right,cap>) -> Solve.Jobs():
  match work:
    case NoJobs{}: Nil{}
    case EmitJob{code,tail}: T.JEmit{code} <> jobs(left,right,cap,tail)
    case Segment{os,oe,ns,ne,_,_,_,_,tail}: T.JSolve{os,oe,ns,ne} <> jobs(left,right,cap,tail)

def credit(-left: C.Chars(),-right: C.Chars(),-cap: Nat,work: Work<left,right,cap>) -> Nat:
  match work:
    case NoJobs{}: 0n
    case EmitJob{_,tail}: 1n+credit(left,right,cap,tail)
    case Segment{_,_,_,_,a,b,_,_,tail}: Nat.add(Credit.credit(Split.mass(a,b)),credit(left,right,cap,tail))

type Axis is Data:
  Old{}
  New{}
  Cost{}

def weights(axis: Axis) -> M.Weights:
  match axis:
    case Old{}: M.old()
    case New{}: M.new()
    case Cost{}: M.price()

def job_size(axis: Axis,+a: C.Chars(),+b: C.Chars()) -> Nat:
  match axis:
    case Old{}: W.width(a)
    case New{}: W.width(b)
    case Cost{}: I.optimal(a,b)

def measure(-left: C.Chars(),-right: C.Chars(),-cap: Nat,+axis: Axis,work: Work<left,right,cap>) -> Nat:
  match work:
    case NoJobs{}: 0n
    case EmitJob{code,tail}: Nat.add(M.count(weights(axis),code),measure(left,right,cap,axis,tail))
    case Segment{_,_,_,_,a,b,_,_,tail}: Nat.add(job_size(axis,a,b),measure(left,right,cap,axis,tail))

type Measures<-left: C.Chars(),-right: C.Chars(),-cap: Nat,-work: Work<left,right,cap>,-n: Nat,-m: Nat,-z: Nat> is Data:
  Measures{old: {measure(left,right,cap,Old{},work) == n : Nat},new: {measure(left,right,cap,New{},work) == m : Nat},cost: {measure(left,right,cap,Cost{},work) == z : Nat}}

def add_fit(+a: Nat,+b: Nat,+fuel: Nat,less: N.le(1n+a,b),fits: N.le(b,1n+fuel)) -> N.le(a,fuel):
  N.le_of_succ_le_succ(a,fuel,N.le_trans(1n+a,b,1n+fuel,less,fits))

type Update<-left: C.Chars(),-right: C.Chars(),-cap: Nat,-dl: Nat,-dr: Nat,-df: Nat,-il: Char,-ir: Char,
  -before: Work<left,right,cap>,-run: T.Ctx<Char> & Solve.Jobs()> is Type:
  Update{vf: Cell.Words(),vb: Cell.Words(),pending: Work<left,right,cap>,
    exact: {run == (Arrays.ctx(left,right,dl,dr,df,il,ir,vf,vb),jobs(left,right,cap,pending)) : T.Ctx<Char> & Solve.Jobs()},
    remaining: N.le(1n+credit(left,right,cap,pending),credit(left,right,cap,before)),
    measures: Measures<left,right,cap,pending,measure(left,right,cap,Old{},before),measure(left,right,cap,New{},before),measure(left,right,cap,Cost{},before)>}

def Expand() -> Type:
  @+left: C.Chars() -> @+right: C.Chars() -> @+a: C.Chars() -> @+b: C.Chars() -> @+cap: Nat -> @+off: U32 ->
  @+dl: Nat -> @+dr: Nat -> @+df: Nat -> @+il: Char -> @+ir: Char -> @+vf: Cell.Words() -> @+vb: Cell.Words() ->
  @+os: U32 -> @+oe: U32 -> @+ns: U32 -> @+ne: U32 -> @+tail: Work<left,right,cap> -> @+window: Job.Segment<left,right,cap,os,oe,ns,ne,a,b> ->
  @+positive: N.lt(0n,Split.mass(a,b)) -> @+layout: Arrays.Layout<left,right,off,cap,dl,dr,df> ->
  Update<left,right,cap,dl,dr,df,il,ir,Segment{os,oe,ns,ne,a,b,window,positive,tail},
    T.plan.then(~Char,T.plan(~Char,~Char.is_eq,Arrays.ctx(left,right,dl,dr,df,il,ir,vf,vb),os,oe,ns,ne,off),jobs(left,right,cap,tail))>
