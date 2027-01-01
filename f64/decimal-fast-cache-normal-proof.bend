import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-fast-order-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-fast-entry-room-proof.bend as Room
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def leading(p: P.Power) -> Bool:
  match p:
    case P.Power{h,_,_,_,_,_}: U32.is_ge(h,2147483648)

def exponent(p: P.Power) -> U32:
  match p:
    case P.Power{_,_,_,_,e,_}: e

def band_at(+cap: Nat,+first: Nat,+h: U32,+b: U32,+c: U32,+d: U32,+word: {L.pow2(32n) == cap : Nat},
    lo: N.le(first,U32.to_nat(h))) ->
    N.le(Nat.mul(Nat.mul(first,cap),Product.block(cap)),Q.rank(F.W4{h,b,c,d},cap)) &
    N.le(1n+Q.rank(F.W4{h,b,c,d},cap),Nat.mul(Product.block(cap),Product.block(cap))):
  +q = Q.rank(F.W4{h,b,c,d},cap)
  +t = Product.block(cap)
  +p = Nat.mul(U32.to_nat(h),cap)
  +r = Q.push(cap,U32.to_nat(h),U32.to_nat(b))
  +s = Q.push(cap,U32.to_nat(c),U32.to_nat(d))
  +x = Nat.mul(Nat.mul(first,cap),t)
  +y = Nat.mul(r,t)
  +z = Q.push(t,r,s)
  (N.le_trans(x,y,q,N.mul_le_mul_right(Nat.mul(first,cap),r,t,N.le_trans(Nat.mul(first,cap),p,r,
    N.mul_le_mul_right(first,U32.to_nat(h),cap,lo),N.le_add_right(p,U32.to_nat(b)))),
    Cell.le_right_at(y,z,q,Equal.sym(Nat,q,z,Product.at_block(cap,F.W4{h,b,c,d})),N.le_add_right(y,s))),
    N.succ_le_of_lt(q,Nat.mul(t,t),Large.rank_bound(cap,h,b,c,d,word)))

def top(p: P.Power) -> U32:
  match p:
    case P.Power{a,_,_,_,_,_}: a

def band(+cap: Nat,+cut: U32,p: P.Power,word: {L.pow2(32n) == cap : Nat},flag: {U32.is_ge(top(p),cut) == True{} : Bool}) ->
    N.le(Nat.mul(Nat.mul(U32.to_nat(cut),cap),Product.block(cap)),Product.power_rank(cap,p)) &
    N.le(1n+Product.power_rank(cap,p),Nat.mul(Product.block(cap),Product.block(cap))):
  match p:
    case P.Power{+a,+b,+c,+d,_,_}:
      +lo = Equal.trans(Bool,Nat.is_le(U32.to_nat(cut),U32.to_nat(a)),U32.is_ge(a,cut),True{},
        Equal.sym(Bool,U32.is_ge(a,cut),Nat.is_le(U32.to_nat(cut),U32.to_nat(a)),W.natural_ge(a,cut)),flag)
      band_at(cap,U32.to_nat(cut),a,b,c,d,word,lo)

def exact_at(+D: Nat,+C: Nat,+e: Nat,+u: Nat,+v: Nat,+w: Nat,+den: Nat,+l: Nat,+h: Nat,
    +p: {Nat.mul(L.pow2(e),D) == den : Nat},
    lower_scale: {Nat.mul(l,L.pow2(e)) == L.pow2(Nat.add(e,u)) : Nat},
    upper_scale: {Nat.mul(h,L.pow2(e)) == L.pow2(Nat.add(e,v)) : Nat},
    a: N.le(l,w),b: N.le(1n+w,h),low: N.le(Nat.mul(w,den),C),high: N.lt(C,Nat.mul(1n+w,den))) ->
    N.le(Nat.mul(L.pow2(Nat.add(e,u)),D),C) & N.lt(C,Nat.mul(L.pow2(Nat.add(e,v)),D)):
  +q = L.pow2(e)
  +x = Nat.mul(l,den)
  +y = Nat.mul(h,den)
  +s = Nat.mul(L.pow2(Nat.add(e,u)),D)
  +t = Nat.mul(L.pow2(Nat.add(e,v)),D)
  +le = Equal.trans(Nat,x,Nat.mul(l,Nat.mul(q,D)),s,
    Equal.cong(Nat,Nat,j => Nat.mul(l,j),den,Nat.mul(q,D),Equal.sym(Nat,Nat.mul(q,D),den,p)),
    Equal.trans(Nat,Nat.mul(l,Nat.mul(q,D)),Nat.mul(Nat.mul(l,q),D),s,Equal.sym(Nat,Nat.mul(Nat.mul(l,q),D),Nat.mul(l,Nat.mul(q,D)),N.mul_assoc(l,q,D)),
      Equal.cong(Nat,Nat,j => Nat.mul(j,D),Nat.mul(l,q),L.pow2(Nat.add(e,u)),lower_scale)))
  +he = Equal.trans(Nat,y,Nat.mul(h,Nat.mul(q,D)),t,
    Equal.cong(Nat,Nat,j => Nat.mul(h,j),den,Nat.mul(q,D),Equal.sym(Nat,Nat.mul(q,D),den,p)),
    Equal.trans(Nat,Nat.mul(h,Nat.mul(q,D)),Nat.mul(Nat.mul(h,q),D),t,Equal.sym(Nat,Nat.mul(Nat.mul(h,q),D),Nat.mul(h,Nat.mul(q,D)),N.mul_assoc(h,q,D)),
      Equal.cong(Nat,Nat,j => Nat.mul(j,D),Nat.mul(h,q),L.pow2(Nat.add(e,v)),upper_scale)))
  (Cell.le_left_at(s,x,C,Equal.sym(Nat,x,s,le),N.le_trans(x,Nat.mul(w,den),C,N.mul_le_mul_right(l,w,den,a),low)),
   Floor.lt_right_at(C,y,t,he,N.lt_of_lt_of_le(C,Nat.mul(1n+w,den),y,high,N.mul_le_mul_right(1n+w,h,den,b))))

def scaled_power(+a: Nat,+b: Nat,+n: Nat,l: {L.pow2(a) == n : Nat}) -> {Nat.mul(n,L.pow2(b)) == L.pow2(Nat.add(b,a)) : Nat}:
  %l : {Nat.mul(_,L.pow2(b)) == L.pow2(Nat.add(b,a)) : Nat}
  Equal.trans(Nat,Nat.mul(L.pow2(a),L.pow2(b)),Nat.mul(L.pow2(b),L.pow2(a)),L.pow2(Nat.add(b,a)),
    N.mul_comm(L.pow2(a),L.pow2(b)),Pow.split_power(b,a,Nat.add(b,a),{==}))
