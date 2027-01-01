import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-cell-proof.bend as Cell
import ./myers-clip-proof.bend as C
import ./myers-emission-proof.bend as E
import ./myers-fill-proof.bend as Fill
import ./myers-index-probe-proof.bend as W
import ./myers-job-arrays-proof.bend as Arr
import ./myers-job-credit-proof.bend as Credit
import ./myers-job-stack-proof.bend as Stack
import ./myers-job-window-proof.bend as Job
import ./myers-job-split-proof.bend as Split
import ./myers-move-measure-proof.bend as M
import ./myers-plan-proof.bend as Plan
import ./myers-segment-word-proof.bend as Word
import ./myers-solver-measure-proof.bend as Solver
import ./myers-start-geometry-proof.bend as Start
import ./myers-walk-cost-proof.bend as Walk
import ./myers-window-meeting-proof.bend as Meet
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def depth(+n: U32) -> Nat: Nat.add(U32.log2(n),1n)
def frontier(+a: C.Chars(),+b: C.Chars()) -> U32: U32.add(Start.off(a,b),Start.off(a,b))
def fuel(+a: C.Chars(),+b: C.Chars()) -> Nat: Nat.add(Nat.mul(8n,Split.mass(a,b)),8n)

def fuel_ok(+a: C.Chars(),+b: C.Chars()) -> N.le(Nat.add(Credit.credit(Split.mass(a,b)),0n),fuel(a,b)):
  +n = Nat.mul(8n,Split.mass(a,b))
  +r = Credit.credit(Split.mass(a,b))
  %Equal.sym(Nat,Nat.add(r,0n),r,N.add_zero(r)) : N.le(_,fuel(a,b))
  N.le_trans(r,n,fuel(a,b),N.sub_le(n,3n),N.le_add_right(n,8n))

def cost(+a: C.Chars(),+b: C.Chars(),+ms: M.Moves(),measure: E.Measure<ms,Nat.add(Nat.add(W.width(a),0n),0n),Nat.add(Nat.add(W.width(b),0n),0n),Nat.add(Nat.add(I.optimal(a,b),0n),0n)>) ->
  {I.price(T.walk(Char,T.canon(ms,0n,0n),a,b)) == I.optimal(a,b) : Nat}:
  E.Measure{ea,eb,ec} = measure
  +fa = Equal.trans(Nat,M.count(M.old(),ms),Nat.add(Nat.add(W.width(a),0n),0n),W.width(a),ea,
    Equal.trans(Nat,Nat.add(Nat.add(W.width(a),0n),0n),Nat.add(W.width(a),0n),W.width(a),N.add_zero(Nat.add(W.width(a),0n)),N.add_zero(W.width(a))))
  +fb = Equal.trans(Nat,M.count(M.new(),ms),Nat.add(Nat.add(W.width(b),0n),0n),W.width(b),eb,
    Equal.trans(Nat,Nat.add(Nat.add(W.width(b),0n),0n),Nat.add(W.width(b),0n),W.width(b),N.add_zero(Nat.add(W.width(b),0n)),N.add_zero(W.width(b))))
  +p = I.optimal(a,b)
  Equal.trans(Nat,I.price(T.walk(Char,T.canon(ms,0n,0n),a,b)),M.count(M.price(),ms),p,Walk.canon_walk(ms,a,b,fa,fb),
    Equal.trans(Nat,M.count(M.price(),ms),Nat.add(Nat.add(p,0n),0n),p,ec,
      Equal.trans(Nat,Nat.add(Nat.add(p,0n),0n),Nat.add(p,0n),p,N.add_zero(Nat.add(p,0n)),N.add_zero(p))))

def solved(+a: C.Chars(),+b: C.Chars(),+x: Char,+y: Char,+cap: Nat,+dl: Nat,+dr: Nat,+df: Nat,
  window: Job.Segment<a,b,cap,0,Start.word(a),0,Start.word(b),a,b>,pos: N.lt(0n,Split.mass(a,b)),layout: Arr.Layout<a,b,Start.off(a,b),cap,dl,dr,df>) ->
  {I.price(T.walk(Char,T.canon(T.solve(~Char,~Char.is_eq,fuel(a,b),(Arr.ctx(a,b,dl,dr,df,x,y,Nil{},Nil{}),[T.JSolve{0,Start.word(a),0,Start.word(b)}]),Start.off(a,b),Nil{}),0n,0n),a,b)) == I.optimal(a,b) : Nat}:
  +off = Start.off(a,b)
  +work : Stack.Work<a,b,cap> = Stack.Segment{0,Start.word(a),0,Start.word(b),a,b,window,pos,Stack.NoJobs{}}
  +ms = T.solve(~Char,~Char.is_eq,fuel(a,b),(Arr.ctx(a,b,dl,dr,df,x,y,Nil{},Nil{}),Stack.jobs(a,b,cap,work)),off,Nil{})
  cost(a,b,ms,Solver.exec(~Plan.expand(),fuel(a,b),a,b,cap,off,dl,dr,df,x,y,Nil{},Nil{},layout,work,Nil{},fuel_ok(a,b)))

def allocated(+a: C.Chars(),+b: C.Chars(),+x: Char,+y: Char,+cap: Nat,+pow: {cap == L.pow2(32n) : Nat},
  +ra: Arr.ArrayRoom<depth(Start.word(a)),W.width(a),cap>,+rb: Arr.ArrayRoom<depth(Start.word(b)),W.width(b),cap>,
  +rf: Arr.ArrayRoom<depth(frontier(a,b)),Meet.mass(U32.to_nat(Start.off(a,b))),cap>,
  pos: N.lt(0n,Split.mass(a,b)),setup: Job.Machine<a,b,Start.off(a,b),cap> & Job.Segment<a,b,cap,0,Start.word(a),0,Start.word(b),a,b>) ->
  {I.price(T.walk(Char,T.moves.go(~Char,~Char.is_eq,x,y,a,b),a,b)) == I.optimal(a,b) : Nat}:
  Arr.ArrayRoom{ad,ar,ac} = ra
  Arr.ArrayRoom{bd,br,bc} = rb
  (machine,window) = setup
  +da = depth(Start.word(a))
  +db = depth(Start.word(b))
  +df = depth(frontier(a,b))
  +off = Start.off(a,b)
  -aa = T.fill(~Char,a,T.array(~Char,Start.word(a),x),0)
  -bb = T.fill(~Char,b,T.array(~Char,Start.word(b),y),0)
  -ff = T.array(~U32,frontier(a,b),0)
  +jobs : List<&2,T.Job> = [T.JSolve{0,Start.word(a),0,Start.word(b)}]
  %Equal.sym(Array<Char>,aa,Arr.old(a,da,x),Fill.filled(~Char,a,da,x,cap,pow,ad,ac,ar)) :
    {I.price(T.walk(Char,T.canon(T.solve(~Char,~Char.is_eq,fuel(a,b),(T.Ctx{_,bb,ff,ff},jobs),off,Nil{}),0n,0n),a,b)) == I.optimal(a,b) : Nat}
  %Equal.sym(Array<Char>,bb,Arr.new(b,db,y),Fill.filled(~Char,b,db,y,cap,pow,bd,bc,br)) :
    {I.price(T.walk(Char,T.canon(T.solve(~Char,~Char.is_eq,fuel(a,b),(T.Ctx{Arr.old(a,da,x),_,ff,ff},jobs),off,Nil{}),0n,0n),a,b)) == I.optimal(a,b) : Nat}
  %Equal.sym(Array<U32>,ff,Cell.array(df,Nil{}),Fill.new_empty(U32,df,0)) :
    {I.price(T.walk(Char,T.canon(T.solve(~Char,~Char.is_eq,fuel(a,b),(T.Ctx{Arr.old(a,da,x),Arr.new(b,db,y),_,_},jobs),off,Nil{}),0n,0n),a,b)) == I.optimal(a,b) : Nat}
  solved(a,b,x,y,cap,da,db,df,window,pos,Arr.Layout{machine,ra,rb,rf})
