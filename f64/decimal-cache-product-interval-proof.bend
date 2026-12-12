import Base
import ./decimal-retained-proof.bend as Order
import ./decimal-fast-div10-proof.bend as Div
import bend-mathlib@0.8.0.0/nat.bend as N

def high(+block: Nat,+w: Nat,+d: Nat) -> Nat: Nat.mul(Nat.mul(2n+w,block),d)
def low(+block: Nat,+w: Nat,+d: Nat) -> Nat: Nat.mul(Nat.mul(w,block),d)

def Endpoint(exact: Bool,+a: Nat,+b: Nat) -> Type:
  match exact:
    case True{}: {a == b : Nat}
    case False{}: N.lt(a,b)

type TableCell<-p: Nat,-d: Nat,-n: Nat,-exact: Bool> is Type:
  TableCell{lower: N.le(Nat.mul(p,d),n),upper: N.lt(n,Nat.mul(1n+p,d)),endpoint: Endpoint(exact,Nat.mul(p,d),n)}

type ProductCell<-block: Nat,-w: Nat,-d: Nat,-n: Nat,-exact: Bool> is Type:
  ProductCell{lower: N.le(low(block,w,d),n),upper: N.lt(n,high(block,w,d)),endpoint: Endpoint(exact,low(block,w,d),n)}

def mul_twice(+a: Nat,+b: Nat,+c: Nat) -> {Nat.mul(Nat.mul(a,b),c) == Nat.mul(b,Nat.mul(a,c)) : Nat}:
  Equal.trans(Nat,Nat.mul(Nat.mul(a,b),c),Nat.mul(Nat.mul(b,a),c),Nat.mul(b,Nat.mul(a,c)),
    Equal.cong(Nat,Nat,j => Nat.mul(j,c),Nat.mul(a,b),Nat.mul(b,a),N.mul_comm(a,b)),N.mul_assoc(b,a,c))

def times_right_le(+a: Nat,+b: Nat,+m: Nat,h: N.le(a,b)) -> N.le(Nat.mul(m,a),Nat.mul(m,b)):
  %N.mul_comm(a,m) : N.le(_,Nat.mul(m,b))
  %N.mul_comm(b,m) : N.le(Nat.mul(a,m),_)
  N.mul_le_mul_right(a,b,m,h)

def times_right_lt(+a: Nat,+b: Nat,+m: Nat,pos: N.lt(0n,m),h: N.lt(a,b)) -> N.lt(Nat.mul(m,a),Nat.mul(m,b)):
  %N.mul_comm(a,m) : N.lt(_,Nat.mul(m,b))
  %N.mul_comm(b,m) : N.lt(Nat.mul(a,m),_)
  Order.scale_strict(a,b,m,pos,h)

def le_right_at(+a: Nat,+b: Nat,+c: Nat,eq: {b == c : Nat},h: N.le(a,b)) -> N.le(a,c):
  %eq : N.le(a,_)
  h

def le_left_at(+a: Nat,+b: Nat,+c: Nat,eq: {a == b : Nat},h: N.le(b,c)) -> N.le(a,c):
  %Equal.sym(Nat,a,b,eq) : N.le(_,c)
  h

def clip_low(+p: Nat,+d: Nat,+n: Nat,+m: Nat,+h: Nat,+r: Nat,exact: {Nat.add(h,r) == Nat.mul(m,p) : Nat},
    table: N.le(Nat.mul(p,d),n)) -> N.le(Nat.mul(h,d),Nat.mul(m,n)):
  +x = Nat.mul(m,p)
  +y = Nat.mul(x,d)
  +a = Nat.mul(h,d)
  +b = Nat.mul(m,Nat.mul(p,d))
  +out = Nat.mul(m,n)
  +min = le_right_at(h,Nat.add(h,r),x,exact,N.le_add_right(h,r))
  N.le_trans(a,y,out,N.mul_le_mul_right(h,x,d,min),
    le_left_at(y,b,out,N.mul_assoc(m,p,d),times_right_le(Nat.mul(p,d),n,m,table)))

def high_sum(+w: Nat,+block: Nat,+r: Nat,+m: Nat,+p: Nat,rank: {Nat.add(Nat.mul(w,block),r) == Nat.mul(m,p) : Nat},
    r_fit: N.lt(r,block),m_fit: N.lt(m,block)) -> N.lt(Nat.mul(m,1n+p),Nat.mul(2n+w,block)):
  +h = Nat.mul(w,block)
  +a = Nat.mul(m,1n+p)
  +x = Nat.add(Nat.mul(m,p),m)
  +y = Nat.add(Nat.add(h,r),m)
  +z = Nat.add(h,Nat.add(r,m))
  +stop = Nat.add(h,Nat.add(block,block))
  +u = Nat.mul(2n+w,block)
  +step = Equal.trans(Nat,a,x,z,N.mul_succ(m,p),
    Equal.trans(Nat,x,y,z,Equal.cong(Nat,Nat,j => Nat.add(j,m),Nat.mul(m,p),Nat.add(h,r),Equal.sym(Nat,Nat.add(h,r),Nat.mul(m,p),rank)),N.add_assoc(h,r,m)))
  +sum = N.add_lt_add_left(Nat.add(r,m),Nat.add(block,block),h,N.add_lt_add(r,m,block,block,r_fit,m_fit))
  +eq = Equal.trans(Nat,stop,Nat.add(Nat.add(block,block),h),u,N.add_comm(h,Nat.add(block,block)),N.add_assoc(block,block,h))
  Div.lt_at(a,z,u,step,(%eq : N.lt(z,_); sum))

def clip_high(+p: Nat,+d: Nat,+n: Nat,+m: Nat,+block: Nat,+w: Nat,+r: Nat,
    rank: {Nat.add(Nat.mul(w,block),r) == Nat.mul(m,p) : Nat},p_m: N.lt(0n,m),p_d: N.lt(0n,d),r_fit: N.lt(r,block),m_fit: N.lt(m,block),
    table: N.lt(n,Nat.mul(1n+p,d))) -> N.lt(Nat.mul(m,n),high(block,w,d)):
  +u : Nat = 1n+p
  +a = Nat.mul(m,Nat.mul(u,d))
  +b = Nat.mul(Nat.mul(m,u),d)
  +out = high(block,w,d)
  N.lt_trans(Nat.mul(m,n),a,out,times_right_lt(n,Nat.mul(u,d),m,p_m,table),
    Div.lt_at(a,b,out,Equal.sym(Nat,b,a,N.mul_assoc(m,u,d)),Order.scale_strict(Nat.mul(m,u),Nat.mul(2n+w,block),d,p_d,
      high_sum(w,block,r,m,p,rank,r_fit,m_fit))))

def gap(+p: Nat,+d: Nat,+n: Nat,+m: Nat,+h: Nat,+r: Nat,rank: {Nat.add(h,r) == Nat.mul(m,p) : Nat},p_m: N.lt(0n,m),
    lo: N.lt(Nat.mul(p,d),n)) -> N.lt(Nat.mul(h,d),Nat.mul(m,n)):
  +x = Nat.mul(m,p)
  +b = Nat.mul(m,Nat.mul(p,d))
  +l = Nat.mul(h,d)
  +hi = Nat.mul(m,n)
  +left = N.mul_le_mul_right(h,x,d,le_right_at(h,Nat.add(h,r),x,rank,N.le_add_right(h,r)))
  N.lt_of_le_of_lt(l,b,hi,le_right_at(l,Nat.mul(x,d),b,N.mul_assoc(m,p,d),left),times_right_lt(Nat.mul(p,d),n,m,p_m,lo))

def residue(+p: Nat,+d: Nat,+n: Nat,+m: Nat,+h: Nat,+r: Nat,rank: {Nat.add(h,r) == Nat.mul(m,p) : Nat},
    p_d: N.lt(0n,d),pos: N.lt(0n,r),lo: N.le(Nat.mul(p,d),n)) -> N.lt(Nat.mul(h,d),Nat.mul(m,n)):
  +x = Nat.mul(m,p)
  +a = Nat.add(h,r)
  +b = Nat.mul(m,Nat.mul(p,d))
  +before = Nat.mul(h,d)
  +after = Nat.mul(x,d)
  +step : N.lt(h,x) = (%rank : N.lt(h,_); %N.add_zero(h) : N.lt(_,a); N.add_lt_add_left(0n,r,h,pos))
  N.lt_of_lt_of_le(before,after,Nat.mul(m,n),Order.scale_strict(h,x,d,p_d,step),
    le_left_at(after,b,Nat.mul(m,n),N.mul_assoc(m,p,d),times_right_le(Nat.mul(p,d),n,m,lo)))

def endpoint(cached: Bool,clean: Bool,+p: Nat,+d: Nat,+n: Nat,+m: Nat,+h: Nat,+r: Nat,
    rank: {Nat.add(h,r) == Nat.mul(m,p) : Nat},p_m: N.lt(0n,m),p_d: N.lt(0n,d),
    power: Endpoint(cached,Nat.mul(p,d),n),remainder: Endpoint(clean,0n,r)) -> Endpoint(Bool.and(cached,clean),Nat.mul(h,d),Nat.mul(m,n)):
  match cached clean:
    case False{} _: gap(p,d,n,m,h,r,rank,p_m,power)
    case True{} False{}:
      +lo = Nat.mul(p,d)
      residue(p,d,n,m,h,r,rank,p_d,remainder,le_right_at(lo,lo,n,power,N.le_refl(lo)))
    case True{} True{}:
      +x = Nat.mul(m,p)
      +h_eq = Equal.trans(Nat,h,Nat.add(h,0n),x,N.add_zero_sym(h),
        Equal.trans(Nat,Nat.add(h,0n),Nat.add(h,r),x,Equal.cong(Nat,Nat,j => Nat.add(h,j),0n,r,remainder),rank))
      Equal.trans(Nat,Nat.mul(h,d),Nat.mul(x,d),Nat.mul(m,n),Equal.cong(Nat,Nat,j => Nat.mul(j,d),h,x,h_eq),
        Equal.trans(Nat,Nat.mul(x,d),Nat.mul(m,Nat.mul(p,d)),Nat.mul(m,n),N.mul_assoc(m,p,d),Equal.cong(Nat,Nat,j => Nat.mul(m,j),Nat.mul(p,d),n,power)))

def exact(+p: Nat,+d: Nat,+n: Nat,+m: Nat,+block: Nat,+w: Nat,+r: Nat,+cached: Bool,+clean: Bool,
    +rank: {Nat.add(Nat.mul(w,block),r) == Nat.mul(m,p) : Nat},+p_m: N.lt(0n,m),+p_d: N.lt(0n,d),r_fit: N.lt(r,block),m_fit: N.lt(m,block),
    table: TableCell<p,d,n,cached>,flag: Endpoint(clean,0n,r)) -> ProductCell<block,w,d,Nat.mul(m,n),Bool.and(cached,clean)>:
  TableCell{+lo,hi,mark} = table
  +h = Nat.mul(w,block)
  ProductCell{clip_low(p,d,n,m,h,r,rank,lo),clip_high(p,d,n,m,block,w,r,rank,p_m,p_d,r_fit,m_fit,hi),
    endpoint(cached,clean,p,d,n,m,h,r,rank,p_m,p_d,mark,flag)}
