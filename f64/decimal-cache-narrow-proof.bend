import Base
import ./decimal-cache-adjacent-proof.bend as A
import ./decimal-estimate-envelope-proof.bend as Order
import ./decimal-retained-proof.bend as R
import ./decimal-limb-proof.bend as Big
import bend-mathlib@0.8.0.0/nat.bend as N

type Endpoint<-ex: Bool,-rank: Nat,-source: Nat> is Data:
  Exact{flag: {ex == True{} : Bool},eq: {rank == source : Nat}}
  Inexact{flag: {ex == False{} : Bool},lt: N.lt(rank,source)}

type Tails<-ex: Bool,-edge: Nat,-lo: Nat,-hi: Nat> is Data:
  ExactTails{flag: {ex == True{} : Bool},lo_eq: {edge == lo : Nat},hi_eq: {edge == hi : Nat}}
  StrictTail{flag: {ex == False{} : Bool},lo_lt: N.lt(edge,lo)}

type TableCell<-w: Nat,-D: Nat,-C: Nat,-ex: Bool> is Data:
  TableCell{lower: N.le(Nat.mul(w,D),C),upper: N.lt(C,Nat.mul(1n+w,D)),flag: Endpoint<ex,Nat.mul(w,D),C>}

def cancel_le(+a: Nat,+b: Nat,+k: Nat,pos: N.lt(0n,k),cmp: N.le(Nat.mul(a,k),Nat.mul(b,k))) -> N.le(a,b):
  Order.cancel(a,b,k,0n,pos,
    (%Equal.sym(Nat,Nat.add(Nat.mul(a,k),0n),Nat.mul(a,k),N.add_zero(Nat.mul(a,k))) : N.le(_,Nat.add(Nat.mul(b,k),0n));
     %Equal.sym(Nat,Nat.add(Nat.mul(b,k),0n),Nat.mul(b,k),N.add_zero(Nat.mul(b,k))) : N.le(Nat.mul(a,k),_); cmp))

def flag_at(+w: Nat,+B: Nat,+D: Nat,+C: Nat,+l: Nat,+h: Nat,+ex: Bool,
    +bp: N.lt(0n,B),+dp: N.lt(0n,D),lower: N.le(Nat.mul(l,D),Nat.mul(C,B)),upper: N.le(Nat.mul(C,B),Nat.mul(h,D)),
    detail: Tails<ex,Nat.mul(w,B),l,h>) -> Endpoint<ex,Nat.mul(w,D),C>:
  match detail:
    case ExactTails{flag,le,he}:
      +x = Nat.mul(w,D)
      +r = Nat.mul(w,B)
      +xp = Nat.mul(x,B)
      +cp = Nat.mul(C,B)
      +le : N.le(xp,cp) = (
        %Equal.sym(Nat,xp,Nat.mul(r,D),Big.product_order(w,D,B)) : N.le(_,cp);
        %Equal.sym(Nat,r,l,le) : N.le(Nat.mul(_,D),cp); lower)
      +he : N.le(cp,xp) = (
        %Equal.sym(Nat,xp,Nat.mul(r,D),Big.product_order(w,D,B)) : N.le(cp,_);
        %Equal.sym(Nat,r,h,he) : N.le(cp,Nat.mul(_,D)); upper)
      Exact{flag,N.le_antisymm(x,C,cancel_le(x,C,B,bp,le),cancel_le(C,x,B,bp,he))}
    case StrictTail{flag,lt}:
      +x = Nat.mul(w,D)
      +v = Nat.mul(l,D)
      +cp = Nat.mul(C,B)
      Inexact{flag,N.lt_of_mul_lt_mul_right(x,C,B,N.lt_of_lt_of_le(Nat.mul(x,B),v,cp,
        (%Equal.sym(Nat,Nat.mul(x,B),Nat.mul(Nat.mul(w,B),D),Big.product_order(w,D,B)) : N.lt(_,v);
         R.scale_strict(Nat.mul(w,B),l,D,dp,lt)),lower))}

def at(+w: Nat,+B: Nat,+D: Nat,+C: Nat,+l: Nat,+h: Nat,+ex: Bool,
    +bp: N.lt(0n,B),+dp: N.lt(0n,D),+lo: N.le(Nat.mul(w,B),l),hi: N.lt(h,Nat.mul(1n+w,B)),
    +enclosed: A.Range<D,Nat.mul(C,B),l,h>,detail: Tails<ex,Nat.mul(w,B),l,h>) -> TableCell<w,D,C,ex>:
  A.Range{+lower,+upper} = enclosed
  +x = Nat.mul(w,D)
  +y = Nat.mul(1n+w,D)
  +c = Nat.mul(C,B)
  +low = Nat.mul(l,D)
  +high = Nat.mul(h,D)
  TableCell{cancel_le(x,C,B,bp,
    N.le_trans(Nat.mul(x,B),low,c,(%Equal.sym(Nat,Nat.mul(x,B),Nat.mul(Nat.mul(w,B),D),Big.product_order(w,D,B)) : N.le(_,low);
      N.mul_le_mul_right(Nat.mul(w,B),l,D,lo)),lower)),
    N.lt_of_mul_lt_mul_right(C,y,B,N.lt_of_le_of_lt(c,high,Nat.mul(y,B),upper,
      (%Equal.sym(Nat,Nat.mul(y,B),Nat.mul(Nat.mul(1n+w,B),D),Big.product_order(1n+w,D,B)) : N.lt(high,_);
       R.scale_strict(h,Nat.mul(1n+w,B),D,dp,hi)))),
    flag_at(w,B,D,C,l,h,ex,bp,dp,lower,upper,detail)}

