import Base
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-reader-align-proof.bend as Add
import ./decimal-reader-cutoff-index-proof.bend as Index
import ./decimal-reader-negative-scale-proof.bend as Sign
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def span(+a: U32,+b: U32,+n: Nat,le: N.le(U32.to_nat(a),U32.to_nat(b)),eq: {U32.to_nat(U32.sub(b,a)) == n : Nat}) ->
    {Nat.add(U32.to_nat(a),n) == U32.to_nat(b) : Nat}:
  +a0 = U32.to_nat(a)
  +b0 = U32.to_nat(b)
  +k = U32.to_nat(U32.sub(b,a))
  Equal.trans(Nat,Nat.add(a0,n),Nat.add(k,a0),b0,
    Equal.trans(Nat,Nat.add(a0,n),Nat.add(n,a0),Nat.add(k,a0),N.add_comm(a0,n),
      Equal.cong(Nat,Nat,t => Nat.add(t,a0),n,k,Equal.sym(Nat,k,n,eq))),Offset.difference(b,a,le))

def index(+eb: U32,+lo: U32,+hi: U32,+limit: Nat,bottom: N.le(U32.to_nat(lo),U32.to_nat(eb)),top: N.le(U32.to_nat(eb),U32.to_nat(hi)),
    span: {Nat.add(U32.to_nat(lo),limit) == U32.to_nat(hi) : Nat}) -> N.le(U32.to_nat(U32.sub(eb,lo)),limit):
  +i = U32.to_nat(U32.sub(eb,lo))
  +a = U32.to_nat(lo)
  +b = U32.to_nat(eb)
  Index.cancel(i,limit,a,(%Equal.sym(Nat,Nat.add(i,a),b,Offset.difference(eb,lo,bottom)) : N.le(_,Nat.add(limit,a)); %N.add_comm(a,limit) : N.le(b,_); %Equal.sym(Nat,Nat.add(a,limit),U32.to_nat(hi),span) : N.le(b,_); top))

def exponent(+eb: U32,+lo: U32,+wb: U32,+center: Nat,bottom: N.le(U32.to_nat(lo),U32.to_nat(eb)),
    base: {Nat.add(U32.to_nat(lo),center) == U32.to_nat(wb) : Nat},offset: Offset.Offset<eb,wb,U32.is_ge(eb,wb)>) ->
    {Nat.add(U32.to_nat(U32.sub(eb,lo)),Offset.minus(eb,wb)) == Nat.add(Offset.plus(eb,wb),center) : Nat}:
  Offset.Offset{balance,p,n} = offset
  +a = U32.to_nat(lo)
  +b = U32.to_nat(eb)
  +i = U32.to_nat(U32.sub(eb,lo))
  +up = Offset.plus(eb,wb)
  +dn = Offset.minus(eb,wb)
  +x = Nat.add(i,dn)
  +y = Nat.add(up,center)
  +z = Nat.add(up,U32.to_nat(wb))
  +left = Equal.trans(Nat,Nat.add(x,a),Nat.add(Nat.add(i,a),dn),z,Sign.swapped(i,dn,a),
    Equal.trans(Nat,Nat.add(Nat.add(i,a),dn),Nat.add(b,dn),z,
      Equal.cong(Nat,Nat,t => Nat.add(t,dn),Nat.add(i,a),b,Offset.difference(eb,lo,bottom)),
      Equal.trans(Nat,Nat.add(b,dn),Nat.add(dn,b),z,N.add_comm(b,dn),Equal.sym(Nat,z,Nat.add(dn,b),balance))))
  +right = Equal.trans(Nat,Nat.add(y,a),Nat.add(up,Nat.add(center,a)),z,N.add_assoc(up,center,a),
    Equal.cong(Nat,Nat,t => Nat.add(up,t),Nat.add(center,a),U32.to_nat(wb),
      Equal.trans(Nat,Nat.add(center,a),Nat.add(a,center),U32.to_nat(wb),N.add_comm(center,a),base)))
  N.add_right_cancel(x,a,y,Equal.trans(Nat,Nat.add(x,a),z,Nat.add(y,a),left,Equal.sym(Nat,Nat.add(y,a),z,right)))

def lift(+e: U32,+offset: U32,+wordbits: Nat,+factor: Nat,+base: Nat,
    word: {L.pow2(32n) == base : Nat},room: N.lt(Nat.add(U32.to_nat(e),U32.to_nat(offset)),base),
    delta: {Nat.add(wordbits,factor) == U32.to_nat(offset) : Nat}) ->
    {Nat.add(Nat.add(wordbits,U32.to_nat(e)),factor) == U32.to_nat(U32.add(e,offset)) : Nat}:
  +j = U32.to_nat(e)
  +k = Nat.add(wordbits,factor)
  +size = U32.to_nat(offset)
  +x = Nat.add(Nat.add(wordbits,j),factor)
  +y = Nat.add(j,k)
  +z = Nat.add(j,size)
  Equal.trans(Nat,x,y,U32.to_nat(U32.add(e,offset)),
    Equal.trans(Nat,x,Nat.add(Nat.add(j,wordbits),factor),y,
      Equal.cong(Nat,Nat,t => Nat.add(t,factor),Nat.add(wordbits,j),Nat.add(j,wordbits),N.add_comm(wordbits,j)),N.add_assoc(j,wordbits,factor)),
    Equal.trans(Nat,y,z,U32.to_nat(U32.add(e,offset)),Equal.cong(Nat,Nat,t => Nat.add(j,t),k,size,delta),
      Equal.sym(Nat,U32.to_nat(U32.add(e,offset)),z,Add.add_width(e,offset,j,size,base,word,{==},{==},room))))
