import Base
import ./f64.bend as F
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-native-binade-proof.bend as Native
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-reader-left-proof.bend as Left
import ./decimal-cache-narrow-proof.bend as Order
import ./decimal-limb-proof.bend as Big
import ./decimal-quotient-word-proof.bend as W
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def min_rank(+n: Nat,+d: Nat,+v: Nat,+D: Nat,+p: Nat,+P: Nat,dp: N.lt(0n,D),pp: N.lt(0n,p),
    lo: N.le(D,v),power: N.le(p,P),cross: {Nat.mul(Nat.mul(n,p),D) == Nat.mul(Nat.mul(v,P),d) : Nat}) -> N.le(d,n):
  +c = Nat.mul(p,D)
  +want = Nat.mul(d,c)
  +u = Nat.mul(c,d)
  +hi = Nat.mul(Nat.mul(v,P),d)
  +q = Nat.mul(Nat.mul(n,p),D)
  +product = N.le_trans(c,Nat.mul(p,v),Nat.mul(P,v),N.mul_le_mul_left(D,v,p,lo),N.mul_le_mul_right(p,P,v,power))
  +cmp : N.le(u,hi) = (%N.mul_comm(P,v) : N.le(u,Nat.mul(_,d)); N.mul_le_mul_right(c,Nat.mul(P,v),d,product))
  +adjust : N.le(want,Nat.mul(n,c)) = (
    %Equal.sym(Nat,want,u,N.mul_comm(d,c)) : N.le(_,Nat.mul(n,c));
    %N.mul_assoc(n,p,D) : N.le(u,_);
    %Equal.sym(Nat,q,hi,cross) : N.le(u,_); cmp)
  Order.cancel_le(d,n,c,Grid.mul_pos(p,D,pp,dp),adjust)

def at_min(+n: Nat,+d: Nat,+x: Nat,+C: Nat,+D: Nat,+bias: Nat,
    dp: N.lt(0n,D),extent: N.le(Nat.add(x,1075n),bias),small: N.le(D,Nat.mul(C,L.pow2(1075n))),
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) -> N.le(d,n):
  +k = Nat.add(x,1075n)
  min_rank(n,d,Nat.mul(C,L.pow2(1075n)),D,L.pow2(k),L.pow2(bias),dp,Field.pow2_pos(k),small,
    Left.power_le(Nat.is_lt(k,bias),k,bias,{==},extent),Native.cross_after(n,d,x,1075n,C,D,bias,ratio))

def not_small(+q: Nat,+n: Nat,+d: Nat,+r: Nat,lower: N.le(d,n),fit: N.lt(r,d),balance: {Nat.add(Nat.mul(q,d),r) == n : Nat}) -> N.lt(0n,q):
  match q:
    case 0n:
      +eq : {r == n : Nat} = (%N.zero_mul(d) : {Nat.add(_,r) == n : Nat}; balance)
      Empty.absurd(N.lt(0n,0n),N.lt_irrefl(d)(N.lt_of_le_of_lt(d,n,d,lower,(%eq : N.lt(_,d); fit))))
    case 1n+t: {==}

def integral(+q: Nat,+n: Nat,+d: Nat,+r: Nat,+x: Nat,+C: Nat,+D: Nat,+bias: Nat,
    cp: N.lt(0n,C),dp: N.lt(0n,d),zero: {r == 0n : Nat},balance: {Nat.add(Nat.mul(q,d),r) == n : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) -> N.lt(0n,q):
  match q:
    case 0n:
      +val = Nat.mul(C,Nat.mul(d,L.pow2(bias)))
      +eq : {0n == n : Nat} = (%N.zero_mul(d) : {Nat.add(_,0n) == n : Nat}; %zero : {Nat.add(0n,_) == n : Nat}; balance)
      +p = L.pow2(x)
      +mid = Nat.mul(Nat.mul(n,p),D)
      +flat = Equal.trans(Nat,0n,mid,val,Equal.cong(Nat,Nat,y => Nat.mul(Nat.mul(y,p),D),0n,n,eq),ratio)
      +pos = Grid.mul_pos(C,Nat.mul(d,L.pow2(bias)),cp,Grid.mul_pos(d,L.pow2(bias),dp,Field.pow2_pos(bias)))
      Empty.absurd(N.lt(0n,0n),N.lt_irrefl(0n)((%Equal.sym(Nat,0n,val,flat) : N.lt(0n,_); pos)))
    case 1n+t: {==}

def exact(+base: Nat,+e: U32,+q: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,+n: Nat,+d: Nat,+r: Nat,
    Dp: N.lt(0n,D),Cp: N.lt(0n,C),small: N.le(D,Nat.mul(C,L.pow2(1075n))),bias_min: N.le(5172n,bias),
    balance: {Nat.add(Nat.mul(W.rank(q,base),d),r) == n : Nat},+fit: N.lt(r,d),
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},ready: Raw.Ready<e,W.rank(q,base),r>) -> N.lt(0n,W.rank(q,base)):
  match ready:
    case Raw.Wide{lo}: N.lt_of_lt_of_le(0n,L.pow2(53n),W.rank(q,base),Field.pow2_pos(53n),lo)
    case Raw.Integral{zero}:
      integral(W.rank(q,base),n,d,r,U32.to_nat(e),C,D,bias,Cp,N.lt_of_le_of_lt(0n,r,d,N.zero_le(r),fit),zero,balance,ratio)
    case Raw.MinExp{at}:
      +x = U32.to_nat(e)
      +le : N.le(x,4097n) = N.le_of_not_lt(4097n,x,(%L.u32_is_lt_nat(4097,e) : {_ == False{} : Bool}; at))
      +extent = N.le_trans(Nat.add(x,1075n),5172n,bias,N.add_le_add_right(x,4097n,1075n,le),bias_min)
      not_small(W.rank(q,base),n,d,r,at_min(n,d,x,C,D,bias,Dp,extent,small,ratio),fit,balance)
