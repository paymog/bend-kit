import Base
import ./pure.bend as T
import ./civil-valid-proof.bend as V
import ./civil-word-proof.bend as W
import ./civil-layout-proof.bend as P
import ./duration-carry-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def zero.mod(+y: U32,+b: U32,+n: Nat,e: {U32.to_nat(b) == n : Nat},p: N.lt(0n,n),
  h: {U32.is_eq(U32.mod(y,b),0) == True{} : Bool}) -> {Nat.mod(U32.to_nat(y),n) == 0n : Nat}:
  +word = U32.mod(y,b)
  +r = U32.to_nat(word)
  +v = Nat.mod(U32.to_nat(y),n)
  +en = W.mod(y,b,U32.to_nat(y),n,{==},e,p)
  +z = N.eq_of_is_eq(r,0n,(%L.u32_is_eq_nat(word,0) : {_ == True{} : Bool}; h))
  Equal.trans(Nat,v,r,0n,Equal.sym(Nat,r,v,en),z)

def is.zero.mod(+y: U32,+b: U32,+n: Nat,e: {U32.to_nat(b) == n : Nat},p: N.lt(0n,n),
  h: {Nat.mod(U32.to_nat(y),n) == 0n : Nat}) -> {U32.is_eq(U32.mod(y,b),0) == True{} : Bool}:
  +word = U32.mod(y,b)
  +r = U32.to_nat(word)
  +v = Nat.mod(U32.to_nat(y),n)
  +en = W.mod(y,b,U32.to_nat(y),n,{==},e,p)
  +z = Equal.trans(Nat,r,v,0n,en,h)
  %Equal.sym(Bool,U32.is_eq(word,0),Nat.is_eq(r,0n),L.u32_is_eq_nat(word,0)) : {_ == True{} : Bool}
  %Equal.sym(Nat,r,0n,z) : {Nat.is_eq(_,0n) == True{} : Bool}
  {==}

def leap.quad(+y: U32,h: {T.Date.is_leap(y) == True{} : Bool}) -> {Nat.mod(U32.to_nat(y),4n) == 0n : Nat}:
  +a = U32.is_eq(U32.mod(y,4),0)
  +b = Bool.or(U32.is_ne(U32.mod(y,100),0),U32.is_eq(U32.mod(y,400),0))
  zero.mod(y,4,4n,{==},{==},V.and.left(a,b,h))

def leap.era(+y: U32,h: {T.Date.is_leap(y) == True{} : Bool},century: {Nat.mod(U32.to_nat(y),100n) == 0n : Nat}) -> {Nat.mod(U32.to_nat(y),400n) == 0n : Nat}:
  +a = U32.is_eq(U32.mod(y,4),0)
  +b = U32.is_eq(U32.mod(y,100),0)
  +c = U32.is_eq(U32.mod(y,400),0)
  +e = is.zero.mod(y,100,100n,{==},{==},century)
  +step : {c == True{} : Bool} = (%e : {Bool.or(Bool.not(_),c) == True{} : Bool}; V.and.right(a,Bool.or(Bool.not(b),c),h))
  zero.mod(y,400,400n,{==},{==},step)

def plus.era(+y: Nat,+era: Nat,+yr: Nat,e: {Nat.add(y,399n) == A.pack(400n,era,yr) : Nat}) ->
  {Nat.add(y,400n) == A.pack(400n,era,1n+yr) : Nat}:
  Equal.trans(Nat,Nat.add(y,400n),1n+Nat.add(y,399n),A.pack(400n,era,1n+yr),N.add_succ(y,399n),
    Equal.cong(Nat,Nat,v => 1n+v,Nat.add(y,399n),A.pack(400n,era,yr),e))

def era.mult(+b: Nat,+factor: Nat,+era: Nat,+d: Nat,e: {Nat.mul(b,factor) == 400n : Nat}) ->
  {Nat.mod(A.pack(400n,era,d),b) == Nat.mod(d,b) : Nat}:
  +m = Nat.mul(400n,era)
  +n = Nat.mul(Nat.mul(b,factor),era)
  +p = Nat.mul(b,Nat.mul(factor,era))
  +e0 = Equal.trans(Nat,m,n,p,Equal.cong(Nat,Nat,v => Nat.mul(v,era),400n,Nat.mul(b,factor),Equal.sym(Nat,Nat.mul(b,factor),400n,e)),N.mul_assoc(b,factor,era))
  Equal.trans(Nat,Nat.mod(A.pack(400n,era,d),b),Nat.mod(Nat.add(d,p),b),Nat.mod(d,b),
    Equal.cong(Nat,Nat,v => Nat.mod(Nat.add(d,v),b),m,p,e0),N.add_mul_mod_self_left(d,b,Nat.mul(factor,era)))

def modulo.shift(+y: Nat,+era: Nat,+yr: Nat,+b: Nat,+factor: Nat,+e: {Nat.mul(b,factor) == 400n : Nat},
  shifted: {Nat.add(y,399n) == A.pack(400n,era,yr) : Nat}) -> {Nat.mod(y,b) == Nat.mod(1n+yr,b) : Nat}:
  +u = Nat.add(y,400n)
  +v = A.pack(400n,era,1n+yr)
  +p = Nat.add(y,Nat.mul(b,factor))
  +start = Equal.trans(Nat,Nat.mod(y,b),Nat.mod(p,b),Nat.mod(u,b),
    Equal.sym(Nat,Nat.mod(p,b),Nat.mod(y,b),N.add_mul_mod_self_left(y,b,factor)),Equal.cong(Nat,Nat,w => Nat.mod(Nat.add(y,w),b),Nat.mul(b,factor),400n,e))
  Equal.trans(Nat,Nat.mod(y,b),Nat.mod(u,b),Nat.mod(1n+yr,b),start,
    Equal.trans(Nat,Nat.mod(u,b),Nat.mod(v,b),Nat.mod(1n+yr,b),Equal.cong(Nat,Nat,w => Nat.mod(w,b),u,v,plus.era(y,era,yr,shifted)),era.mult(b,factor,era,1n+yr,e)))

def rem.plus(+yr: Nat,+b: Nat) -> {Nat.mod(1n+yr,1n+b) == Nat.mod(1n+Nat.mod(yr,1n+b),1n+b) : Nat}:
  +w : Nat = 1n+b
  +q = Nat.div(yr,w)
  +r = Nat.mod(yr,w)
  +h = Equal.cong(Nat,Nat,v => 1n+v,yr,A.pack(w,q,r),P.unpack(yr,b))
  Equal.trans(Nat,Nat.mod(1n+yr,w),Nat.mod(A.pack(w,q,1n+r),w),Nat.mod(1n+r,w),
    Equal.cong(Nat,Nat,v => Nat.mod(v,w),1n+yr,A.pack(w,q,1n+r),h),N.add_mul_mod_self_left(1n+r,w,q))

def rem.last.case(small: Bool,+r: Nat,+b: Nat,e: {Nat.is_lt(1n+r,1n+b) == small : Bool},h: N.le(r,b),
  z: {Nat.mod(1n+r,1n+b) == 0n : Nat}) -> {r == b : Nat}:
  match small:
    case True{}:
      +no = Equal.trans(Nat,1n+r,Nat.mod(1n+r,1n+b),0n,Equal.sym(Nat,Nat.mod(1n+r,1n+b),1n+r,N.mod_eq_of_lt(1n+r,1n+b,e)),z)
      Empty.absurd({r == b : Nat},N.succ_ne_zero(r)(no))
    case False{}:
      N.le_antisymm(r,b,h,N.le_of_succ_le_succ(b,r,N.le_of_not_lt(1n+r,1n+b,e)))

def rem.last(+yr: Nat,+b: Nat,z: {Nat.mod(1n+yr,1n+b) == 0n : Nat}) -> {Nat.mod(yr,1n+b) == b : Nat}:
  +r = Nat.mod(yr,1n+b)
  rem.last.case(Nat.is_lt(1n+r,1n+b),r,b,{==},N.le_of_lt_succ(r,b,N.mod_lt(yr,b)),
    Equal.trans(Nat,Nat.mod(1n+r,1n+b),Nat.mod(1n+yr,1n+b),0n,Equal.sym(Nat,Nat.mod(1n+yr,1n+b),Nat.mod(1n+r,1n+b),rem.plus(yr,b)),z))

def march.quad(+y: U32,+era: Nat,+yr: Nat,h: {T.Date.is_leap(y) == True{} : Bool},e: {Nat.add(U32.to_nat(y),399n) == A.pack(400n,era,yr) : Nat}) -> {Nat.mod(yr,4n) == 3n : Nat}:
  +v = U32.to_nat(y)
  +p = modulo.shift(v,era,yr,4n,100n,{==},e)
  rem.last(yr,3n,Equal.trans(Nat,Nat.mod(1n+yr,4n),Nat.mod(v,4n),0n,Equal.sym(Nat,Nat.mod(v,4n),Nat.mod(1n+yr,4n),p),leap.quad(y,h)))

def mod.hundred.quad(+yr: Nat) -> {Nat.mod(yr,4n) == Nat.mod(Nat.mod(yr,100n),4n) : Nat}:
  +c = Nat.div(yr,100n)
  +r = Nat.mod(yr,100n)
  +packed = A.pack(100n,c,r)
  +x = Nat.mul(100n,c)
  +eq = Equal.trans(Nat,x,Nat.mul(Nat.mul(4n,25n),c),Nat.mul(4n,Nat.mul(25n,c)),{==},N.mul_assoc(4n,25n,c))
  Equal.trans(Nat,Nat.mod(yr,4n),Nat.mod(packed,4n),Nat.mod(r,4n),
    Equal.cong(Nat,Nat,v => Nat.mod(v,4n),yr,packed,P.unpack(yr,99n)),
    Equal.trans(Nat,Nat.mod(packed,4n),Nat.mod(A.pack(4n,Nat.mul(25n,c),r),4n),Nat.mod(r,4n),
      Equal.cong(Nat,Nat,v => Nat.mod(Nat.add(r,v),4n),x,Nat.mul(4n,Nat.mul(25n,c)),eq),N.add_mul_mod_self_left(r,4n,Nat.mul(25n,c))))

def century.last(+yr: Nat,e: {Nat.div(Nat.mod(yr,100n),4n) == 24n : Nat},j: {Nat.mod(yr,4n) == 3n : Nat}) ->
  {Nat.mod(1n+yr,100n) == 0n : Nat}:
  +r = Nat.mod(yr,100n)
  +v = Nat.mod(r,4n)
  +j1 = Equal.trans(Nat,v,Nat.mod(yr,4n),3n,Equal.sym(Nat,Nat.mod(yr,4n),v,mod.hundred.quad(yr)),j)
  +e1 : {r == 99n : Nat} = (%e : {r == A.pack(4n,_,3n) : Nat};
    %j1 : {r == A.pack(4n,Nat.div(r,4n),_) : Nat}; P.unpack(r,3n))
  Equal.trans(Nat,Nat.mod(1n+yr,100n),Nat.mod(1n+r,100n),0n,rem.plus(yr,99n),
    Equal.trans(Nat,Nat.mod(1n+r,100n),Nat.mod(100n,100n),0n,Equal.cong(Nat,Nat,u => Nat.mod(1n+u,100n),r,99n,e1),{==}))

def march.end(+y: U32,+era: Nat,+yr: Nat,+h: {T.Date.is_leap(y) == True{} : Bool},+e: {Nat.add(U32.to_nat(y),399n) == A.pack(400n,era,yr) : Nat},
  quad: {Nat.div(Nat.mod(yr,100n),4n) == 24n : Nat},within: N.lt(yr,400n)) -> {Nat.div(yr,100n) == 3n : Nat}:
  +v = U32.to_nat(y)
  +t = modulo.shift(v,era,yr,100n,4n,{==},e)
  +cent = Equal.trans(Nat,Nat.mod(v,100n),Nat.mod(1n+yr,100n),0n,t,century.last(yr,quad,march.quad(y,era,yr,h,e)))
  +wide = modulo.shift(v,era,yr,400n,1n,N.mul_one(400n),e)
  +zero = Equal.trans(Nat,Nat.mod(1n+yr,400n),Nat.mod(v,400n),0n,
    Equal.sym(Nat,Nat.mod(v,400n),Nat.mod(1n+yr,400n),wide),leap.era(y,h,cent))
  +same = Equal.trans(Nat,yr,Nat.mod(yr,400n),399n,Equal.sym(Nat,Nat.mod(yr,400n),yr,N.mod_eq_of_lt(yr,400n,within)),rem.last(yr,399n,zero))
  Equal.trans(Nat,Nat.div(yr,100n),Nat.div(399n,100n),3n,Equal.cong(Nat,Nat,w => Nat.div(w,100n),yr,399n,same),{==})
