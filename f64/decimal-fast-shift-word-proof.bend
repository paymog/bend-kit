import Base
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-estimate-signed-proof.bend as Signed
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-fast-floor-proof.bend as Floor
import bend-mathlib@0.8.0.0/nat.bend as N

def amount(+be: U32,+e: U32) -> U32: U32.sub(U32.sub(3061,e),be)

type Shift<-be: Nat,-e: Nat,-bits: Nat,-s: Nat> is Data:
  Shift{sum: {Nat.add(s,Nat.add(be,e)) == 3061n : Nat},at_least: N.le(Nat.add(bits,3n),s),at_most: N.le(s,Nat.add(bits,9n))}

def bounds(+be: Nat,+e: Nat,+b: Nat,+s: Nat,+rank: {Nat.add(s,Nat.add(be,e)) == 3061n : Nat},
    lower: N.le(3052n,Nat.add(Nat.add(be,e),b)),upper: N.le(Nat.add(Nat.add(be,e),b),3058n)) -> Shift<be,e,b,s>:
  +sum = Nat.add(be,e)
  +g = Nat.add(sum,b)
  +x = Nat.add(s,g)
  +y = Nat.add(3061n,b)
  +p = Nat.add(b,3n)
  +q = Nat.add(b,9n)
  +base = Equal.trans(Nat,x,Nat.add(Nat.add(s,sum),b),y,Equal.sym(Nat,Nat.add(Nat.add(s,sum),b),x,N.add_assoc(s,sum,b)),
    Equal.cong(Nat,Nat,j => Nat.add(j,b),Nat.add(s,sum),3061n,rank))
  +lo = Equal.trans(Nat,Nat.add(p,3058n),Nat.add(b,3061n),x,N.add_assoc(b,3n,3058n),
    Equal.trans(Nat,Nat.add(b,3061n),y,x,N.add_comm(b,3061n),Equal.sym(Nat,x,y,base)))
  +hi = Equal.trans(Nat,Nat.add(q,3052n),Nat.add(b,3061n),x,N.add_assoc(b,9n,3052n),
    Equal.trans(Nat,Nat.add(b,3061n),y,x,N.add_comm(b,3061n),Equal.sym(Nat,x,y,base)))
  +low = Cell.le_left_at(Nat.add(p,3058n),x,Nat.add(s,3058n),lo,N.add_le_add_left(g,3058n,s,upper))
  +high = Cell.le_right_at(Nat.add(s,3052n),x,Nat.add(q,3052n),Equal.sym(Nat,Nat.add(q,3052n),x,hi),N.add_le_add_left(3052n,g,s,lower))
  Shift{rank,Signed.cancel(p,s,3058n,low),Signed.cancel(s,q,3052n,high)}

def rank_at(+be: U32,+e: U32,+fit: N.le(Nat.add(U32.to_nat(be),U32.to_nat(e)),3061n)) ->
    {Nat.add(U32.to_nat(amount(be,e)),Nat.add(U32.to_nat(be),U32.to_nat(e))) == 3061n : Nat}:
  +b = U32.to_nat(be)
  +c = U32.to_nat(e)
  +head = U32.sub(3061,e)
  +t = U32.to_nat(head)
  +s = U32.to_nat(amount(be,e))
  +exp_fit = N.le_trans(c,Nat.add(b,c),3061n,N.le_add_left(c,b),fit)
  +top = Offset.difference(3061,e,exp_fit)
  +tail = Signed.cancel(b,t,c,Cell.le_right_at(Nat.add(b,c),3061n,Nat.add(t,c),Equal.sym(Nat,Nat.add(t,c),3061n,top),fit))
  Equal.trans(Nat,Nat.add(s,Nat.add(b,c)),Nat.add(Nat.add(s,b),c),3061n,
    Equal.sym(Nat,Nat.add(Nat.add(s,b),c),Nat.add(s,Nat.add(b,c)),N.add_assoc(s,b,c)),
    Equal.trans(Nat,Nat.add(Nat.add(s,b),c),Nat.add(t,c),3061n,
      Equal.cong(Nat,Nat,j => Nat.add(j,c),Nat.add(s,b),t,Offset.difference(head,be,tail)),top))

def exact(+be: U32,+e: U32,+b: Nat,+lower: N.le(3052n,Nat.add(Nat.add(U32.to_nat(be),U32.to_nat(e)),b)),
    +upper: N.le(Nat.add(Nat.add(U32.to_nat(be),U32.to_nat(e)),b),3058n)) -> Shift<U32.to_nat(be),U32.to_nat(e),b,U32.to_nat(amount(be,e))>:
  +a = Nat.add(U32.to_nat(be),U32.to_nat(e))
  +r = N.le_trans(a,Nat.add(a,b),3058n,N.le_add_right(a,b),upper)
  bounds(U32.to_nat(be),U32.to_nat(e),b,U32.to_nat(amount(be,e)),rank_at(be,e,N.le_trans(a,3058n,3061n,r,{==})),lower,upper)
