import Base
import ./f64.bend as F
import ./decimal-reader-left-proof.bend as Left
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-retained-proof.bend as Round
import ./decimal-quotient-word-proof.bend as W
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scale_bound(+mantissa: Nat,+top: Nat,+shift: Nat,+last: Nat,
    before: N.lt(mantissa,L.pow2(1n+top)),fit: N.le(Nat.add(top,shift),last)) -> N.lt(Nat.mul(mantissa,L.pow2(shift)),L.pow2(1n+last)):
  +p = L.pow2(shift)
  +step = L.pow2(1n+top)
  +n = Nat.add(1n+top,shift)
  +v = Nat.mul(mantissa,p)
  +u = Nat.mul(step,p)
  +end : Nat = 1n+last
  +ok : N.le(n,end) = fit
  +le : N.le(u,L.pow2(end)) = (%Equal.sym(Nat,u,L.pow2(n),Equal.sym(Nat,L.pow2(n),u,Field.pow2_add(1n+top,shift))) :
    N.le(_,L.pow2(end)); Left.power_le(Nat.is_lt(n,end),n,end,{==},ok))
  N.lt_of_lt_of_le(v,u,L.pow2(end),Round.scale_strict(mantissa,step,p,Field.pow2_pos(shift),before),le)

def widened_cap(+v: Nat,+low: Nat,+high: Nat,+cap: Nat,
    bound: N.lt(v,L.pow2(low)),span: N.lt(low,high),eq: {L.pow2(high) == cap : Nat}) -> N.lt(v,cap):
  %eq : N.lt(v,_)
  N.lt_trans(v,L.pow2(low),L.pow2(high),bound,Field.pow2_lt(low,high,span))

type Shifted<-base: Nat,-lim: Nat,-w: F.W4,-k: U32> is Data:
  Shifted{rank: {W.rank(F.W4.shl(w,k),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat},
    room: N.lt(W.rank(F.W4.shl(w,k),base),Nat.mul(lim,Wide.cube(base)))}

def packed(+base: Nat,+lim: Nat,+w: F.W4,+k: U32,
    lim117: {L.pow2(117n) == Nat.mul(lim,Wide.cube(base)) : Nat},before: N.lt(Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))),L.pow2(117n)),
    +rank: {W.rank(F.W4.shl(w,k),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat}) -> Shifted<base,lim,w,k>:
  +x = W.rank(F.W4.shl(w,k),base)
  +y = Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k)))
  Shifted{rank,(%Equal.sym(Nat,x,y,rank) : N.lt(_,Nat.mul(lim,Wide.cube(base))); %lim117 : N.lt(y,_); before)}

def exact(+base: Nat,+lim: Nat,+w: F.W4,+k: U32,+top: Nat,word: {L.pow2(32n) == base : Nat},
    bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    cap: {L.pow2(128n) == Wide.capacity(base) : Nat},lim117: {L.pow2(117n) == Nat.mul(lim,Wide.cube(base)) : Nat},
    before: N.lt(W.rank(w,base),L.pow2(1n+top)),+fit: N.le(Nat.add(top,U32.to_nat(k)),116n)) -> Shifted<base,lim,w,k>:
  +r = U32.to_nat(k)
  +v = W.rank(w,base)
  +p = Nat.mul(v,L.pow2(r))
  +sum = Nat.add(top,r)
  +bound = scale_bound(v,top,r,116n,before,fit)
  +count = N.lt_of_le_of_lt(r,116n,128n,N.le_trans(r,sum,116n,N.le_add_left(r,top),fit),{==})
  packed(base,lim,w,k,lim117,bound,Wide.exact(base,k,w,word,count,bp,two,three,widened_cap(p,117n,128n,Wide.capacity(base),bound,{==},cap)))
