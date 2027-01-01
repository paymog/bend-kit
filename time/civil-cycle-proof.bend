import Base
import ./civil-quotient-proof.bend as Q
import ./duration-carry-proof.bend as A
import bend-mathlib@0.8.0.0/nat.bend as N

def quotient.at(+b: Nat,+q: Nat,+r: Nat,+x: Nat,e: {x == A.pack(b,q,r) : Nat},h: N.lt(r,b)) -> {Nat.div(x,b) == q : Nat}:
  %Equal.sym(Nat,x,A.pack(b,q,r),e) : {Nat.div(_,b) == q : Nat}
  A.quotient(b,q,r,h)

def zero.at(+b: Nat,+x: Nat,h: N.lt(x,1n+b)) -> {Nat.div(x,1n+b) == 0n : Nat}:
  N.div_eq_zero_of_le(x,b,N.le_of_lt_succ(x,b,h))

def no.lt.zero(+x: Nat,e: {x == 0n : Nat},p: N.lt(0n,x)) -> Empty:
  N.lt_zero(0n)((%e : N.lt(0n,_); p))

def pack.upper(+b: Nat,+q: Nat,+r: Nat,h: N.lt(r,b)) -> N.lt(A.pack(b,q,r),Nat.mul(b,1n+q)):
  +w = Nat.mul(b,q)
  +e = Equal.trans(Nat,Nat.mul(b,1n+q),Nat.add(w,b),Nat.add(b,w),N.mul_succ(b,q),N.add_comm(w,b))
  %Equal.sym(Nat,Nat.mul(b,1n+q),Nat.add(b,w),e) : N.lt(A.pack(b,q,r),_)
  N.add_lt_add_right(r,b,w,h)

def pack.below(+b: Nat,+q: Nat,+r: Nat,+end: Nat,h: N.lt(r,b),k: N.lt(q,end)) -> N.lt(A.pack(b,q,r),Nat.mul(b,end)):
  N.lt_of_lt_of_le(A.pack(b,q,r),Nat.mul(b,1n+q),Nat.mul(b,end),pack.upper(b,q,r,h),
    N.mul_le_mul_left(1n+q,end,b,N.succ_le_of_lt(q,end,k)))

type Century<-width: Nat,-end: Nat,-z: Nat,-c: Nat> is Data:
  Century{extra: Nat, below: N.lt(z,1n+end), century_quotient: {Nat.div(z,width) == Nat.add(c,extra) : Nat}, last_quotient: {Nat.div(z,end) == extra : Nat}}

def below.capacity(+width: Nat,+last: Nat,+c: Nat,+r: Nat,+z: Nat,h: N.lt(r,width),hc: N.lt(c,4n),
  e: {z == A.pack(width,c,r) : Nat},last_eq: {Nat.mul(width,4n) == 1n+last : Nat}) -> N.lt(z,1n+last):
  %last_eq : N.lt(z,_)
  %Equal.sym(Nat,z,A.pack(width,c,r),e) : N.lt(_,Nat.mul(width,4n))
  pack.below(width,c,r,4n,h,hc)

def century.common(+width: Nat,+last: Nat,+c: Nat,+r: Nat,+z: Nat,+h: N.lt(r,width),hc: N.lt(c,4n),
  +e: {z == A.pack(width,c,r) : Nat},last_eq: {Nat.mul(width,4n) == 1n+last : Nat}) -> Century<width,1n+last,z,c>:
  +p = below.capacity(width,last,c,r,z,h,hc,e,last_eq)
  +v = Nat.div(z,width)
  +q = Equal.trans(Nat,v,c,Nat.add(c,0n),quotient.at(width,c,r,z,e,h),N.add_zero_sym(c))
  Century{0n,N.lt_trans(z,1n+last,1n+1n+last,p,N.lt_succ_self(1n+last)),q,zero.at(last,z,p)}

def div.self(+d: Nat,h: N.lt(0n,d)) -> {Nat.div(d,d) == 1n : Nat}:
  +e = Equal.trans(Nat,A.pack(d,1n,0n),Nat.mul(d,1n),d,{==},N.mul_one(d))
  quotient.at(d,1n,0n,d,Equal.sym(Nat,A.pack(d,1n,0n),d,e),h)

def century.last(+width: Nat,+z: Nat,+p: N.lt(0n,width),+ez: {z == Nat.mul(width,4n) : Nat}) -> Century<width,z,z,3n>:
  +num = Nat.mul(width,4n)
  +pos : N.lt(0n,z) = (%Equal.sym(Nat,z,num,ez) : N.lt(0n,_); N.lt_of_lt_of_le(0n,width,num,p,
    (%N.mul_one(width) : N.le(_,num); N.mul_le_mul_left(1n,4n,width,{==}))))
  Century{1n,N.lt_succ_self(z),quotient.at(width,4n,0n,z,ez,p),div.self(z,pos)}

def large.residue(+b: Nat,+k: Nat,+r: Nat,h: N.le(b,r)) -> {A.pack(b,k,r) == A.pack(b,1n+k,Nat.sub(r,b)) : Nat}:
  +s = Nat.sub(r,b)
  +n = Nat.mul(b,k)
  +v = Nat.add(s,b)
  +t = Nat.mul(b,1n+k)
  +a = Nat.add(v,n)
  +d = Nat.add(n,b)
  Equal.trans(Nat,A.pack(b,k,r),a,A.pack(b,1n+k,s),
    Equal.cong(Nat,Nat,u => Nat.add(u,n),r,v,Equal.sym(Nat,v,r,N.sub_add_cancel(r,b,h))),
    Equal.trans(Nat,a,Nat.add(s,Nat.add(b,n)),A.pack(b,1n+k,s),N.add_assoc(s,b,n),
      Equal.cong(Nat,Nat,u => Nat.add(s,u),Nat.add(b,n),t,
        Equal.trans(Nat,Nat.add(b,n),d,t,N.add_comm(b,n),N.mul_succ_sym(b,k)))))

def less.twice(+b: Nat,+r: Nat,h: N.lt(r,Nat.add(b,b)),lo: N.le(b,r)) -> N.lt(Nat.sub(r,b),b):
  +s = Nat.sub(r,b)
  %N.add_lt_add_iff_right_sym(s,b,b) : {_ == True{} : Bool}
  %Equal.sym(Nat,Nat.add(s,b),r,N.sub_add_cancel(r,b,lo)) : N.lt(_,Nat.add(b,b))
  h

type Block<-width: Nat,-k: Nat,-z: Nat,-d: Nat> is Data:
  Block{step: Nat, quotient: {Nat.div(z,width) == Nat.add(k,step) : Nat}, fits: N.le(step,d), residual: N.lt(Nat.sub(d,step),365n)}

def block.case(small: Bool,+b: Nat,+k: Nat,+r: Nat,+z: Nat,+d: Nat,
  +flag: {Nat.is_lt(r,b) == small : Bool},full: N.lt(r,Nat.add(b,b)),e: {z == A.pack(b,k,r) : Nat},
  short: N.lt(r,b) -> N.lt(d,365n),long: N.le(b,r) -> N.le(1n,d),days: N.le(d,365n)) -> Block<b,k,z,d>:
  match small:
    case True{}:
      +q = quotient.at(b,k,r,z,e,flag)
      +bound : N.lt(Nat.sub(d,0n),365n) = (%Equal.sym(Nat,Nat.sub(d,0n),d,N.sub_zero(d)) : N.lt(_,365n); short(flag))
      Block{0n,Equal.trans(Nat,Nat.div(z,b),k,Nat.add(k,0n),q,N.add_zero_sym(k)),N.zero_le(d),bound}
    case False{}:
      +has = N.le_of_not_lt(r,b,flag)
      +r1 = Nat.sub(r,b)
      +packed = A.pack(b,1n+k,r1)
      +same = Equal.trans(Nat,z,A.pack(b,k,r),packed,e,large.residue(b,k,r,has))
      +q = quotient.at(b,1n+k,r1,z,same,less.twice(b,r,full,has))
      +shift : {1n+k == Nat.add(k,1n) : Nat} = Equal.trans(Nat,1n+k,1n+Nat.add(k,0n),Nat.add(k,1n),
        Equal.cong(Nat,Nat,v => 1n+v,k,Nat.add(k,0n),N.add_zero_sym(k)),N.add_succ_sym(k,0n))
      +p = long(has)
      +lt = N.lt_of_le_of_lt(Nat.sub(d,1n),Nat.sub(365n,1n),365n,N.sub_le_sub_right(d,365n,days,1n),{==})
      Block{1n,Equal.trans(Nat,Nat.div(z,b),1n+k,Nat.add(k,1n),q,shift),p,lt}
