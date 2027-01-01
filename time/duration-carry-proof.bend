import Base
import ./duration-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bit(c: Bool) -> Nat:
  match c:
    case False{}: 0n
    case True{}: 1n

def pack(+r: Nat,+c: Nat,+n: Nat) -> Nat: Nat.add(n,Nat.mul(r,c))

def balance(c: Bool,+base: U32,+n: U32,+r: Nat,e: {U32.to_nat(base) == r : Nat},
  t: {U32.is_ge(n,base) == c : Bool}) -> {pack(r,bit(c),U32.to_nat(D.carry.nanos(c,base,n))) == U32.to_nat(n) : Nat}:
  match c:
    case False{}:
      +v = U32.to_nat(n)
      %Equal.sym(Nat,Nat.mul(r,0n),0n,N.mul_zero(r)) : {Nat.add(v,_) == v : Nat}
      N.add_zero(v)
    case True{}:
      +b = U32.to_nat(base)
      +x = U32.to_nat(n)
      +v = U32.to_nat(U32.sub(n,base))
      +h = Equal.trans(Bool,Nat.is_le(b,x),U32.is_ge(n,base),True{},
        Equal.sym(Bool,U32.is_ge(n,base),Nat.is_le(b,x),D.ge(n,base)),t)
      +rr = Equal.trans(Nat,Nat.mul(r,1n),r,b,N.mul_one(r),Equal.sym(Nat,b,r,e))
      Equal.trans(Nat,Nat.add(v,Nat.mul(r,1n)),Nat.add(v,b),x,Equal.cong(Nat,Nat,q => Nat.add(v,q),Nat.mul(r,1n),b,rr),
        Equal.trans(Nat,Nat.add(v,b),Nat.add(b,v),x,N.add_comm(v,b),L.u32_sub_prefix(n,base,x,h,{==})))

def swap_tail(+x: Nat,+y: Nat,+z: Nat) -> {Nat.add(Nat.add(x,y),z) == Nat.add(Nat.add(x,z),y) : Nat}:
  Equal.trans(Nat,Nat.add(Nat.add(x,y),z),Nat.add(x,Nat.add(y,z)),Nat.add(Nat.add(x,z),y),N.add_assoc(x,y,z),
    Equal.trans(Nat,Nat.add(x,Nat.add(y,z)),Nat.add(x,Nat.add(z,y)),Nat.add(Nat.add(x,z),y),
      Equal.cong(Nat,Nat,v => Nat.add(x,v),Nat.add(y,z),Nat.add(z,y),N.add_comm(y,z)),
      Equal.sym(Nat,Nat.add(Nat.add(x,z),y),Nat.add(x,Nat.add(z,y)),N.add_assoc(x,z,y))))

def add.extra(+r: Nat,+x: Nat,+t: Nat,+c0: Nat,+c1: Nat,+n0: Nat,+n1: Nat,
  e0: {pack(r,c0,n0) == x : Nat},e1: {pack(r,c1,n1) == Nat.add(n0,t) : Nat}) ->
  {pack(r,Nat.add(c0,c1),n1) == Nat.add(x,t) : Nat}:
  +rc0 = Nat.mul(r,c0)
  +rc1 = Nat.mul(r,c1)
  +s = Nat.mul(r,Nat.add(c0,c1))
  +v = Nat.add(n0,t)
  +middle = Nat.add(Nat.add(n1,rc1),rc0)
  +first = Equal.trans(Nat,Nat.add(n1,s),Nat.add(n1,Nat.add(rc0,rc1)),middle,
    Equal.cong(Nat,Nat,w => Nat.add(n1,w),s,Nat.add(rc0,rc1),N.mul_add(r,c0,c1)),
    Equal.trans(Nat,Nat.add(n1,Nat.add(rc0,rc1)),Nat.add(n1,Nat.add(rc1,rc0)),middle,
      Equal.cong(Nat,Nat,w => Nat.add(n1,w),Nat.add(rc0,rc1),Nat.add(rc1,rc0),N.add_comm(rc0,rc1)),
      Equal.sym(Nat,middle,Nat.add(n1,Nat.add(rc1,rc0)),N.add_assoc(n1,rc1,rc0))))
  +end = Equal.trans(Nat,middle,Nat.add(v,rc0),Nat.add(x,t),
    Equal.cong(Nat,Nat,w => Nat.add(w,rc0),Nat.add(n1,rc1),v,e1),
    Equal.trans(Nat,Nat.add(v,rc0),Nat.add(Nat.add(n0,rc0),t),Nat.add(x,t),swap_tail(n0,t,rc0),
      Equal.cong(Nat,Nat,w => Nat.add(w,t),Nat.add(n0,rc0),x,e0)))
  Equal.trans(Nat,Nat.add(n1,s),middle,Nat.add(x,t),first,end)

def quotient(b: Nat,+c: Nat,+n: Nat,h: N.lt(n,b)) -> {Nat.div(pack(b,c,n),b) == c : Nat}:
  match b:
    case 0n: Empty.absurd({Nat.div(pack(0n,c,n),0n) == c : Nat},N.lt_zero(n)(h))
    case 1n+ +p:
      +q = Nat.div(n,1n+p)
      +zero = N.div_eq_zero_of_le(n,p,N.le_of_lt_succ(n,p,h))
      Equal.trans(Nat,Nat.div(pack(1n+p,c,n),1n+p),Nat.add(q,c),c,N.add_mul_div_left(n,c,p),
        Equal.trans(Nat,Nat.add(q,c),Nat.add(0n,c),c,Equal.cong(Nat,Nat,v => Nat.add(v,c),q,0n,zero),N.zero_add(c)))

def remainder(+r: Nat,+c: Nat,+n: Nat,h: N.lt(n,r)) -> {Nat.mod(pack(r,c,n),r) == n : Nat}:
  Equal.trans(Nat,Nat.mod(pack(r,c,n),r),Nat.mod(n,r),n,N.add_mul_mod_self_left(n,r,c),N.mod_eq_of_lt(n,r,h))

def same_carry(+r: Nat,+c: Nat,+d: Nat,+n: Nat,+m: Nat,h: N.lt(n,r),j: N.lt(m,r),
  e: {pack(r,c,n) == pack(r,d,m) : Nat}) -> {c == d : Nat}:
  +a = Nat.div(pack(r,c,n),r)
  +b = Nat.div(pack(r,d,m),r)
  Equal.trans(Nat,c,a,d,Equal.sym(Nat,a,c,quotient(r,c,n,h)),
    Equal.trans(Nat,a,b,d,Equal.cong(Nat,Nat,x => Nat.div(x,r),pack(r,c,n),pack(r,d,m),e),quotient(r,d,m,j)))

def same_nanos(+r: Nat,+c: Nat,+d: Nat,+n: Nat,+m: Nat,h: N.lt(n,r),j: N.lt(m,r),
  e: {pack(r,c,n) == pack(r,d,m) : Nat}) -> {n == m : Nat}:
  +a = Nat.mod(pack(r,c,n),r)
  +b = Nat.mod(pack(r,d,m),r)
  Equal.trans(Nat,n,a,m,Equal.sym(Nat,a,n,remainder(r,c,n,h)),
    Equal.trans(Nat,a,b,m,Equal.cong(Nat,Nat,x => Nat.mod(x,r),pack(r,c,n),pack(r,d,m),e),remainder(r,d,m,j)))
