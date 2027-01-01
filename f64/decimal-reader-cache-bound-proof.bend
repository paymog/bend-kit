import Base
import ./decimal-reader-left-proof.bend as Shift
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def base_pow(+a: Nat,+b: Nat,k: Nat,+le: N.le(a,b)) -> N.le(Nat.pow(a,k),Nat.pow(b,k)):
  match k:
    case 0n: {==}
    case 1n+ +p:
      +u = Nat.pow(a,p)
      +v = Nat.pow(b,p)
      N.le_trans(Nat.mul(a,u),Nat.mul(b,u),Nat.mul(b,v),N.mul_le_mul_right(a,b,u,le),N.mul_le_mul_left(u,v,b,base_pow(a,b,p,le)))

def radix_cap(+k: Nat,+end: Nat,+base: Nat,+b: Nat,+w: Nat,
    eq: {L.pow2(w) == b : Nat},fit: N.le(base,b),extent: N.le(Nat.mul(k,w),end)) ->
    N.le(Nat.pow(base,k),L.pow2(end)):
  +p = Nat.pow(base,k)
  +q = L.pow2(Nat.mul(k,w))
  +at : N.le(p,q) = (%Big.block_power(k,w) : N.le(p,_);
    %Equal.sym(Nat,L.pow2(w),b,eq) : N.le(p,Nat.pow(_,k)); base_pow(base,b,k,fit))
  N.le_trans(p,q,L.pow2(end),at,Shift.power_le(Nat.is_lt(Nat.mul(k,w),end),Nat.mul(k,w),end,{==},extent))

def exp_order_at(b: Bool,+a: Nat,+k: Nat,cmp: {Nat.is_lt(k,a) == b : Bool},le: N.le(L.pow2(a),L.pow2(k))) -> N.le(a,k):
  match b:
    case False{}: N.le_of_not_lt(k,a,cmp)
    case True{}: Empty.absurd(N.le(a,k),N.lt_irrefl(L.pow2(k))(N.lt_of_lt_of_le(L.pow2(k),L.pow2(a),L.pow2(k),Field.pow2_lt(k,a,cmp),le)))

def exp_order(+a: Nat,+k: Nat,le: N.le(L.pow2(a),L.pow2(k))) -> N.le(a,k):
  exp_order_at(Nat.is_lt(k,a),a,k,{==},le)


def exp_strict_at(b: Bool,+a: Nat,+k: Nat,test: {Nat.is_lt(a,k) == b : Bool},lt: N.lt(L.pow2(a),L.pow2(k))) -> N.lt(a,k):
  match b:
    case True{}: test
    case False{}:
      +le = N.le_of_not_lt(a,k,test)
      +power = Shift.power_le(Nat.is_lt(k,a),k,a,{==},le)
      Empty.absurd(N.lt(a,k),N.lt_irrefl(L.pow2(a))(N.lt_of_lt_of_le(L.pow2(a),L.pow2(k),L.pow2(a),lt,power)))

def exp_strict(+a: Nat,+k: Nat,lt: N.lt(L.pow2(a),L.pow2(k))) -> N.lt(a,k):
  exp_strict_at(Nat.is_lt(a,k),a,k,{==},lt)
def floor_at(+p: Nat,+d: Nat,+exp: Nat,+limit: Nat,+num: Nat,
    rank: N.le(1n,p),den: N.le(1n,d),
    lower: N.le(Nat.mul(p,Nat.mul(L.pow2(exp),d)),num),upper: N.le(num,L.pow2(limit))) -> N.le(exp,limit):
  +v = L.pow2(exp)
  +f = Nat.mul(v,d)
  +n = Nat.mul(p,f)
  +a : N.le(v,f) = (%N.mul_one(v) : N.le(_,f); N.mul_le_mul_left(1n,d,v,den))
  +b : N.le(f,n) = (%N.one_mul(f) : N.le(_,n); N.mul_le_mul_right(1n,p,f,rank))
  exp_order(exp,limit,N.le_trans(v,n,L.pow2(limit),N.le_trans(v,f,n,a,b),N.le_trans(n,num,L.pow2(limit),lower,upper)))

def window_room(+m: Nat,+a: Nat,+b: Nat,+factor: Nat,+mantissa: N.lt(m,L.pow2(a)),
    bound: {L.pow2(b) == factor : Nat},gap: N.lt(1n+a,b)) -> N.lt(1n+Nat.double(m),factor):
  +x = Nat.double(m)
  +y = L.pow2(1n+a)
  +z = L.pow2(a)
  +less : N.lt(x,y) = (%N.double_eq_add_sym(m) : N.lt(_,y); %N.double_eq_add_sym(z) : N.lt(Nat.add(m,m),_);
    N.lt_trans(Nat.add(m,m),Nat.add(z,m),Nat.add(z,z),N.add_lt_add_right(m,z,m,mantissa),N.add_lt_add_left(m,z,z,mantissa)))
  +le = N.lt_of_le_of_lt(1n+x,y,L.pow2(b),N.succ_le_of_lt(x,y,less),Field.pow2_lt(1n+a,b,gap))
  Equal.trans(Bool,Nat.is_lt(1n+x,factor),Nat.is_lt(1n+x,L.pow2(b)),True{},
    Equal.cong(Nat,Bool,t => Nat.is_lt(1n+x,t),factor,L.pow2(b),Equal.sym(Nat,L.pow2(b),factor,bound)),le)
