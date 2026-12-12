import Base
import ./decimal-retained-proof.bend as Scale
import ./decimal-wide-add-proof.bend as Wide
import ./decimal-fast-capacity-proof.bend as Capacity
import ./decimal-reader-normalize-proof.bend as Norm
import ./decimal-reader-left-wide-proof.bend as Native
import ./decimal-reader-round-cell-proof.bend as Round
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def grow(+m: Nat,+scale: Nat,p: N.lt(0n,m)) -> N.le(scale,Nat.mul(m,scale)):
  %N.one_mul(scale) : N.le(_,Nat.mul(m,scale))
  N.mul_le_mul_right(1n,m,scale,N.succ_le_of_lt(0n,m,p))

def enough(+m: Nat,+n: Nat,+x: Nat,+scale: Nat,+max: Nat,first: N.lt(0n,m),second: N.lt(n,max),spacing: N.lt(max,scale),
    rank: {x == Nat.mul(m,scale) : Nat}) -> N.le(Nat.add(2n,n),x):
  +p = Nat.mul(m,scale)
  +below = N.succ_le_succ(1n+n,max,N.succ_le_of_lt(n,max,second))
  +above = N.succ_le_of_lt(max,scale,spacing)
  +all = N.le_trans(2n+n,1n+max,scale,below,above)
  %Equal.sym(Nat,x,p,rank) : N.le(2n+n,_)
  N.le_trans(2n+n,scale,p,all,grow(m,scale,first))

def sum_bound(+m: Nat,+n: Nat,+x: Nat,+y: Nat,+scale: Nat,+max: Nat,+cap: Nat,
    first: N.lt(m,max),second: N.lt(n,max),pos: N.lt(0n,scale),
    rx: {x == Nat.mul(m,scale) : Nat},ry: {y == Nat.mul(n,scale) : Nat},limit: N.le(Nat.mul(Nat.add(max,max),scale),cap)) ->
    N.lt(Nat.add(x,y),cap):
  +t = Nat.add(m,n)
  +large = Nat.add(max,max)
  +p = Nat.mul(t,scale)
  +q = Nat.mul(large,scale)
  +lt = N.lt_trans(t,Nat.add(max,n),large,N.add_lt_add_right(m,max,n,first),N.add_lt_add_left(n,max,max,second))
  +wide = N.lt_of_lt_of_le(p,q,cap,Scale.scale_strict(t,large,scale,pos,lt),limit)
  %Equal.sym(Nat,x,Nat.mul(m,scale),rx) : N.lt(Nat.add(_,y),cap)
  %Equal.sym(Nat,y,Nat.mul(n,scale),ry) : N.lt(Nat.add(Nat.mul(m,scale),_),cap)
  %N.add_mul(m,n,scale) : N.lt(_,cap)
  wide

def limit_at(+scale: Nat,+max: Nat,+cap: Nat,wide: {L.pow2(118n) == Nat.mul(Nat.add(max,max),scale) : Nat},capacity: {L.pow2(128n) == cap : Nat}) ->
    N.le(Nat.mul(Nat.add(max,max),scale),cap):
  %wide : N.le(_,cap)
  %capacity : N.le(L.pow2(118n),_)
  N.le_of_lt(L.pow2(118n),L.pow2(128n),Field.pow2_lt(118n,128n,{==}))

def arithmetic(+base: Nat,+scale: Nat,+max: Nat,+cap: Nat,
    radix: {L.pow2(32n) == base : Nat},full: {L.pow2(64n) == scale : Nat},mantissa: {L.pow2(53n) == max : Nat},
    cube: {L.pow2(96n) == Native.cube(base) : Nat},capacity: {Wide.capacity(base) == cap : Nat}) -> N.le(Nat.mul(Nat.add(max,max),scale),cap):
  +rank = Capacity.mul_power(1n,53n,54n,2n,max,{==},mantissa,{==})
  +eq = Equal.trans(Nat,Nat.mul(2n,max),Nat.double(max),Nat.add(max,max),Round.twice(max),N.double_eq_add(max))
  +double = Norm.power_at(54n,Nat.mul(2n,max),Nat.add(max,max),rank,eq)
  +wide = Capacity.mul_power(54n,64n,118n,Nat.add(max,max),scale,double,full,{==})
  +limit = Capacity.mul_power(32n,96n,128n,base,Native.cube(base),radix,cube,{==})
  +cap_eq = Equal.trans(Nat,Nat.mul(base,Native.cube(base)),Wide.capacity(base),cap,{==},capacity)
  limit_at(scale,max,cap,wide,Norm.power_at(128n,Nat.mul(base,Native.cube(base)),cap,limit,cap_eq))
