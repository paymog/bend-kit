import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-estimate-margin-proof.bend as Marg
import ./decimal-estimate-room-proof.bend as Room
import ./decimal-estimate-slope-proof.bend as Slope
import ./decimal-estimate-word-proof.bend as W
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def product(+a: Nat,+b: Nat,+p: Nat,+q: Nat) ->
    {Nat.mul(Nat.mul(a,p),Nat.mul(b,q)) == Nat.mul(Nat.mul(a,b),Nat.mul(p,q)) : Nat}:
  +ap = Nat.mul(a,p)
  +bq = Nat.mul(b,q)
  +ab = Nat.mul(a,b)
  +pq = Nat.mul(p,q)
  +left = Nat.mul(Nat.mul(ap,b),q)
  +right = Nat.mul(Nat.mul(ab,p),q)
  Equal.trans(Nat,Nat.mul(ap,bq),left,Nat.mul(ab,pq),Equal.sym(Nat,left,Nat.mul(ap,bq),N.mul_assoc(ap,b,q)),
    Equal.trans(Nat,left,right,Nat.mul(ab,pq),Equal.cong(Nat,Nat,k => Nat.mul(k,q),Nat.mul(ap,b),Nat.mul(ab,p),Big.product_order(a,p,b)),N.mul_assoc(ab,p,q)))

def gap(+z: Nat,+d: Nat,+a: Nat,+b: Nat,+p: Nat,+q: Nat,+stride: Nat,+u: Nat,+max: Nat,
    zb: N.le(z,Nat.mul(a,p)),db: N.le(d,Nat.mul(b,q)),scaled: {Nat.mul(p,q) == Nat.mul(stride,u) : Nat},
    count: {Nat.mul(Nat.mul(a,b),stride) == max : Nat}) -> N.le(Nat.mul(z,d),Nat.mul(max,u)):
  +ab = Nat.mul(a,b)
  +ap = Nat.mul(a,p)
  +bq = Nat.mul(b,q)
  +big = Nat.mul(ap,bq)
  +n = Nat.mul(z,d)
  +mid = Nat.mul(ap,d)
  +ed = Equal.trans(Nat,big,Nat.mul(ab,Nat.mul(p,q)),Nat.mul(max,u),product(a,b,p,q),
    Equal.trans(Nat,Nat.mul(ab,Nat.mul(p,q)),Nat.mul(ab,Nat.mul(stride,u)),Nat.mul(max,u),
      Equal.cong(Nat,Nat,k => Nat.mul(ab,k),Nat.mul(p,q),Nat.mul(stride,u),scaled),
      Equal.trans(Nat,Nat.mul(ab,Nat.mul(stride,u)),Nat.mul(Nat.mul(ab,stride),u),Nat.mul(max,u),
        Equal.sym(Nat,Nat.mul(Nat.mul(ab,stride),u),Nat.mul(ab,Nat.mul(stride,u)),N.mul_assoc(ab,stride,u)),
        Equal.cong(Nat,Nat,k => Nat.mul(k,u),Nat.mul(ab,stride),max,count))))
  %ed : N.le(n,_)
  N.le_trans(n,mid,big,N.mul_le_mul_right(z,ap,d,zb),N.mul_le_mul_left(d,bq,ap,db))

def power_scaled(+i: Nat,+j: Nat,+k: Nat,+s: Nat,+w: Nat,eq: {Nat.add(i,j) == k : Nat},ee: {Nat.add(s,w) == k : Nat}) ->
    {Nat.mul(L.pow2(i),L.pow2(j)) == Nat.mul(L.pow2(s),L.pow2(w)) : Nat}:
  +p = Nat.mul(L.pow2(i),L.pow2(j))
  +q = Nat.mul(L.pow2(s),L.pow2(w))
  Equal.trans(Nat,p,L.pow2(k),q,Room.split_power(i,j,k,eq),Equal.sym(Nat,q,L.pow2(k),Room.split_power(s,w,k,ee)))

# Keep the four powers folded until after their exponent equality is checked.
def power_gap(+z: Nat,+d: Nat,+a: Nat,+b: Nat,+i: Nat,+j: Nat,+k: Nat,+s: Nat,+w: Nat,+max: Nat,
    zb: N.le(z,Nat.mul(a,L.pow2(i))),db: N.le(d,Nat.mul(b,L.pow2(j))),eq: {Nat.add(i,j) == k : Nat},ee: {Nat.add(s,w) == k : Nat},
    count: {Nat.mul(Nat.mul(a,b),L.pow2(s)) == max : Nat}) -> N.le(Nat.mul(z,d),Nat.mul(max,L.pow2(w))):
  gap(z,d,a,b,L.pow2(i),L.pow2(j),L.pow2(s),L.pow2(w),max,zb,db,power_scaled(i,j,k,s,w,eq,ee),count)

def z_fit(+x: Nat,fit: N.le(x,2099n)) -> N.le(Nat.add(x,24n),Nat.mul(3n,L.pow2(10n))):
  N.le_trans(Nat.add(x,24n),2123n,Nat.mul(3n,L.pow2(10n)),N.add_le_add_right(x,2099n,24n,fit),{==})

def delta53() -> N.le(U32.to_nat(11915),L.pow2(14n)):
  Slope.weak_low(11915,16383,14n,14,{==},{==},{==})

def delta10_room(+limit: U32,+cap: Nat,e: {U32.to_nat(limit) == cap : Nat},check: {U32.is_le(2698,limit) == True{} : Bool}) -> N.le(U32.to_nat(2698),cap):
  %e : N.le(U32.to_nat(2698),_)
  %L.u32_is_le_nat(2698,limit) : {_ == True{} : Bool}
  check

def delta10() -> N.le(U32.to_nat(2698),Nat.mul(3n,L.pow2(10n))):
  delta10_room(3072,Nat.mul(3n,L.pow2(10n)),{==},{==})

def pow_one(+i: Nat) -> {L.pow2(i) == Nat.mul(1n,L.pow2(i)) : Nat}:
  Equal.sym(Nat,Nat.mul(1n,L.pow2(i)),L.pow2(i),N.one_mul(L.pow2(i)))

def delta53_mul(+x: Nat,fit: N.le(x,2099n)) -> N.le(Nat.mul(Nat.add(x,24n),U32.to_nat(11915)),Nat.mul(192n,L.pow2(18n))):
  power_gap(Nat.add(x,24n),U32.to_nat(11915),3n,1n,10n,14n,24n,6n,18n,192n,z_fit(x,fit),
    (%Equal.sym(Nat,L.pow2(14n),Nat.mul(1n,L.pow2(14n)),pow_one(14n)) : N.le(U32.to_nat(11915),_); delta53()),{==},{==},{==})

def delta10_mul(+x: Nat,fit: N.le(x,2099n)) -> N.le(Nat.mul(Nat.add(x,24n),U32.to_nat(2698)),Nat.mul(36n,L.pow2(18n))):
  power_gap(Nat.add(x,24n),U32.to_nat(2698),3n,3n,10n,10n,20n,2n,18n,36n,z_fit(x,fit),delta10(),{==},{==},{==})

def lower_slope(+x: U32,bound: N.le(U32.to_nat(x),2099n),proof: W.Estimate<78913,x,L.pow2(18n)>) ->
    Marg.Between<U32.to_nat(W.estimate(78913,x)),U32.to_nat(x),53n,16n,3788n,4196n>:
  W.Estimate{division,range,index} = proof
  +value = U32.to_nat(x)
  +u = L.pow2(18n)
  +q = U32.to_nat(W.quotient(78913,x))
  +k = U32.to_nat(W.estimate(78913,x))
  +r = W.remainder(78913,x)
  Marg.lifted(k,value,24n,53n,16n,3404n,3812n,3788n,4196n,{==},{==},
    Marg.below(q,r,u,Nat.add(value,24n),U32.to_nat(78913),k,53n,16n,70n,U32.to_nat(11915),3404n,3812n,192n,3649n,
      division,index,Slope.negative(),Field.pow2_pos(18n),N.le_of_lt(r,u,range),delta53_mul(value,bound),{==},{==},{==}))

def upper_slope(+x: U32,bound: N.le(U32.to_nat(x),2099n),proof: W.Estimate<78913,x,L.pow2(18n)>) ->
    Marg.Between<U32.to_nat(W.estimate(78913,x)),U32.to_nat(x),10n,3n,735n,812n>:
  W.Estimate{division,range,index} = proof
  +value = U32.to_nat(x)
  +u = L.pow2(18n)
  +q = U32.to_nat(W.quotient(78913,x))
  +k = U32.to_nat(W.estimate(78913,x))
  +r = W.remainder(78913,x)
  Marg.lifted(k,value,24n,10n,3n,663n,740n,735n,812n,{==},{==},
    Marg.above(q,r,u,Nat.add(value,24n),U32.to_nat(78913),k,10n,3n,70n,U32.to_nat(2698),663n,740n,36n,736n,
      division,index,Slope.positive(),Field.pow2_pos(18n),N.le_of_lt(r,u,range),delta10_mul(value,bound),{==},{==},{==}))

def exact(+x: U32,+bound: N.le(U32.to_nat(x),2099n)) ->
    Marg.Between<U32.to_nat(W.estimate(78913,x)),U32.to_nat(x),53n,16n,3788n,4196n> &
    Marg.Between<U32.to_nat(W.estimate(78913,x)),U32.to_nat(x),10n,3n,735n,812n>:
  +proof = Room.shipped(x,bound)
  (lower_slope(x,bound,proof),upper_slope(x,bound,proof))
