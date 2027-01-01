import Base
import ./add-aligned-residue-proof.bend as R
import ./decimal-estimate-room-proof.bend as P
import ./decimal-fast-rational-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient_floor(+q: Nat,+d: Nat,+r: Nat,+b: Nat,tail: {R.source(q,d,r) == b : Nat}) -> N.le(Nat.mul(q,d),b):
  %tail : N.le(Nat.mul(q,d),_)
  N.le_add_right(Nat.mul(q,d),r)

def no_loss(+n: Nat,+k: Nat,+scale: Nat,+m: Nat,+q: Nat,+r: Nat,+b: Nat,
    full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},tail: {R.source(q,L.pow2(k),r) == b : Nat},fit: N.lt(r,L.pow2(k)),room: N.le(k,n)) -> {r == 0n : Nat}:
  +c = Nat.sub(n,k)
  +d = L.pow2(k)
  +p = L.pow2(c)
  +u = Nat.mul(m,p)
  +pos = Field.pow2_pos(k)
  +sum = Equal.trans(Nat,Nat.add(k,c),Nat.add(c,k),n,N.add_comm(k,c),N.sub_add_cancel(n,k,room))
  +eq = Equal.trans(Nat,L.pow2(n),Nat.mul(d,p),Nat.mul(p,d),Equal.sym(Nat,Nat.mul(d,p),L.pow2(n),P.split_power(k,c,n,sum)),N.mul_comm(d,p))
  +rhs = Equal.trans(Nat,R.source(u,d,0n),Nat.mul(u,d),b,N.add_zero(Nat.mul(u,d)),
    Equal.trans(Nat,Nat.mul(u,d),Nat.mul(m,Nat.mul(p,d)),b,N.mul_assoc(m,p,d),
      Equal.trans(Nat,Nat.mul(m,Nat.mul(p,d)),Nat.mul(m,scale),b,
        Equal.cong(Nat,Nat,x => Nat.mul(m,x),Nat.mul(p,d),scale,Equal.trans(Nat,Nat.mul(p,d),L.pow2(n),scale,Equal.sym(Nat,L.pow2(n),Nat.mul(p,d),eq),full)),pack)))
  Equal.trans(Nat,r,Nat.mod(b,d),0n,L.mod_unique(q,r,b,d,fit,tail),Equal.sym(Nat,0n,Nat.mod(b,d),L.mod_unique(u,0n,b,d,pos,rhs)))

def gap_at(short: Bool,+n: Nat,+k: Nat,+scale: Nat,+m: Nat,+q: Nat,+r: Nat,+b: Nat,
    flag: {Nat.is_lt(n,k) == short : Bool},full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},
    tail: {R.source(q,L.pow2(k),r) == b : Nat},fit: N.lt(r,L.pow2(k)),loss: N.lt(0n,r)) -> N.lt(n,k):
  match short:
    case True{}: flag
    case False{}:
      +zero = no_loss(n,k,scale,m,q,r,b,full,pack,tail,fit,N.le_of_not_lt(n,k,flag))
      Empty.absurd(N.lt(n,k),N.lt_irrefl(0n)((%zero : N.lt(0n,_); loss)))

def wide_gap(+n: Nat,+k: Nat,+scale: Nat,+m: Nat,+q: Nat,+r: Nat,+b: Nat,
    full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},
    tail: {R.source(q,L.pow2(k),r) == b : Nat},fit: N.lt(r,L.pow2(k)),loss: N.lt(0n,r)) -> N.lt(n,k):
  gap_at(Nat.is_lt(n,k),n,k,scale,m,q,r,b,{==},full,pack,tail,fit,loss)

def margin(+n: Nat,+k: Nat,+scale: Nat,+m: Nat,+q: Nat,+r: Nat,+a: Nat,+b: Nat,
    +full: {L.pow2(n) == scale : Nat},+pack: {Nat.mul(m,scale) == b : Nat},
    +tail: {R.source(q,L.pow2(k),r) == b : Nat},fit: N.lt(r,L.pow2(k)),loss: N.lt(0n,r),room: N.le(Nat.add(2n,m),a)) -> N.le(Nat.add(2n,q),a):
  +kd = L.pow2(k)
  +lt = wide_gap(n,k,scale,m,q,r,b,full,pack,tail,fit,loss)
  +pow : N.le(scale,kd) = (%full : N.le(_,kd); N.le_of_lt(L.pow2(n),kd,Field.pow2_lt(n,k,lt)))
  +to : N.le(b,Nat.mul(m,kd)) = (%pack : N.le(_,Nat.mul(m,kd)); N.mul_le_mul_left(scale,kd,m,pow))
  +bound = N.le_trans(Nat.mul(q,kd),b,Nat.mul(m,kd),quotient_floor(q,kd,r,b,tail),to)
  +qm = Order.reduce_le(Nat.is_le(q,m),q,m,kd,{==},Field.pow2_pos(k),bound)
  N.le_trans(Nat.add(2n,q),Nat.add(2n,m),a,N.add_le_add_left(q,m,2n,qm),room)

def quotient_le(+q: Nat,+d: Nat,+r: Nat,+b: Nat,+a: Nat,dp: N.lt(0n,d),tail: {R.source(q,d,r) == b : Nat},source: N.le(b,Nat.mul(a,d))) -> N.le(q,a):
  Order.reduce_le(Nat.is_le(q,a),q,a,d,{==},dp,N.le_trans(Nat.mul(q,d),b,Nat.mul(a,d),quotient_floor(q,d,r,b,tail),source))
