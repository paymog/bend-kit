import Base
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-binade-exponent-proof.bend as Index
import ./decimal-reader-left-route-proof.bend as Left
import ./decimal-reader-right-route-proof.bend as Right
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-negative-scale-proof.bend as Scale
import ./decimal-norm-exponent-proof.bend as Exp
import ./decimal-sub-proof.bend as Sub
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Position<-t: Nat,-x: Nat,-be: Nat> is Data:
  Normal{index: {Nat.add(t,x) == Nat.add(be,4212n) : Nat},above_floor: N.lt(1n,be)}
  Clipped{cap: N.le(Nat.add(t,x),4213n),minimum: {be == 1n : Nat}}

def exact(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+a: Nat,+be: Nat,+t: Nat,dp: N.lt(0n,d),Dp: N.lt(0n,D),
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    native: Band.Band<n,d,t>,physical: Plan.Position<C,D,a,q,be>) -> Position<t,x,be>:
  match physical:
    case Plan.Normal{band,above}: Normal{Plan.normal_index(n,d,x,q,C,D,a,be,t,dp,Dp,center,ratio,native,band),above}
    case Plan.Floor{+minimum,upper}:
      Clipped{Plan.floor_index(n,d,x,q,C,D,a,t,dp,Dp,(%minimum : {Nat.add(a,1075n) == Nat.add(_,q) : Nat}; center),ratio,native,upper),minimum}

def floor_room(+e: U32,+top: U32,span: N.le(Nat.add(U32.to_nat(top),U32.to_nat(e)),4213n),
    native: Exp.Fits(e,U32.sub(e,4097),4097)) -> N.le(Nat.add(U32.to_nat(top),U32.to_nat(U32.sub(e,4097))),116n):
  (high,calc) = native
  +t = U32.to_nat(top)
  +x = U32.to_nat(e)
  +k = U32.to_nat(U32.sub(e,4097))
  +p = Nat.add(t,k)
  +a = Nat.add(t,x)
  +b = Nat.add(t,Nat.add(4097n,k))
  +c = Nat.add(t,Nat.add(k,4097n))
  +z = Nat.add(p,4097n)
  +eq : {a == z : Nat} = Equal.trans(Nat,a,b,z,
    Equal.cong(Nat,Nat,v => Nat.add(t,v),x,Nat.add(4097n,k),Equal.sym(Nat,Nat.add(4097n,k),x,calc)),
    Equal.trans(Nat,b,c,z,Equal.cong(Nat,Nat,v => Nat.add(t,v),Nat.add(4097n,k),Nat.add(k,4097n),N.add_comm(4097n,k)),
      Equal.sym(Nat,z,c,N.add_assoc(t,k,4097n))))
  %N.add_sub_cancel(p,4097n) : N.le(_,116n)
  N.sub_le_sub_right(z,4213n,(%eq : N.le(_,4213n); span),4097n)

def room_limit(+top: U32,+k: Nat,fit: N.le(Nat.add(U32.to_nat(top),k),116n),head: N.le(U32.to_nat(top),116n)) -> N.le(k,U32.to_nat(Left.amount(top))):
  +t = U32.to_nat(top)
  +u = U32.to_nat(Left.amount(top))
  %Equal.sym(Nat,u,Nat.sub(116n,t),L.u32_sub_nat(116,top,head)) : N.le(k,_)
  Sub.remain(t,116n,k,fit)

def right_room(+e: U32,+top: U32,+be: Nat,+base: Nat,
    head: N.le(116n,U32.to_nat(top)),index: {Nat.add(U32.to_nat(top),U32.to_nat(e)) == Nat.add(be,4212n) : Nat},
    finite: N.le(be,2046n),cap: N.lt(6142n,base)) -> N.lt(Nat.add(U32.to_nat(e),U32.to_nat(Right.amount(top))),base):
  +x = U32.to_nat(e)
  +t = U32.to_nat(top)
  +k = U32.to_nat(Right.amount(top))
  +adj = Nat.add(4096n,be)
  +grid = Equal.trans(Nat,Nat.add(t,x),Nat.add(be,4212n),Nat.add(116n,adj),index,N.add_comm(be,4212n))
  +same = Index.right_exact(x,t,adj,k,116n,Right.width(top,head),grid)
  %Equal.sym(Nat,Nat.add(x,k),adj,same) : N.lt(_,base)
  N.lt_of_le_of_lt(adj,6142n,base,N.add_le_add_left(be,2046n,4096n,finite),cap)

def stable(+x: Nat,+be: Nat,index: {Nat.add(116n,x) == Nat.add(be,4212n) : Nat}) -> {x == Nat.add(4096n,be) : Nat}:
  +out = Nat.add(4096n,be)
  N.add_left_cancel(116n,x,out,Equal.trans(Nat,Nat.add(116n,x),Nat.add(be,4212n),Nat.add(116n,out),index,N.add_comm(be,4212n)))

def at_floor(+x: Nat,high: N.le(4097n,x),span: N.le(Nat.add(116n,x),4213n)) -> {x == 4097n : Nat}:
  +y = Nat.add(x,116n)
  +hi : N.le(y,4213n) = (%N.add_comm(116n,x) : N.le(_,4213n); span)
  N.le_antisymm(x,4097n,(%N.add_sub_cancel(x,116n) : N.le(_,4097n); N.sub_le_sub_right(y,4213n,hi,116n)),high)

def no_right(+x: Nat,+t: Nat,high: N.le(4097n,x),top: N.lt(116n,t),span: N.le(Nat.add(t,x),4213n)) -> Empty:
  +t0 = Nat.add(t,4097n)
  +t1 = Nat.add(t,x)
  +lt = N.add_lt_add_right(116n,t,4097n,top)
  +le = N.add_le_add_left(4097n,x,t,high)
  N.lt_irrefl(4213n)(N.lt_of_lt_of_le(4213n,t0,4213n,lt,N.le_trans(t0,t1,4213n,le,span)))
