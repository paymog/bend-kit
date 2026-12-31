import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-estimate-word-proof.bend as Word
import ./decimal-fast-div10-proof.bend as D
import ./mul-round-radix-proof.bend as Powers
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def next(+x: Nat,+v: Nat) -> N.lt(x,Nat.mul(1n+Nat.div(x,1n+v),1n+v)):
  +q = Nat.div(x,1n+v)
  N.lt_of_not_le(Nat.mul(1n+q,1n+v),x,
    (%N.le_div_iff_mul_le(1n+q,x,v) : {_ == False{} : Bool}; N.not_le_of_lt(q,1n+q,N.lt_succ_self(q))))

def ceiling(+b: Nat,+h: Nat,+l: Nat,fit: N.lt(l,b)) -> N.lt(Nat.add(Nat.mul(h,b),l),Nat.mul(1n+h,b)):
  %Equal.sym(Nat,Nat.mul(1n+h,b),Nat.add(Nat.mul(h,b),b),N.succ_mul(h,b)) : N.lt(Nat.add(Nat.mul(h,b),l),_)
  N.add_lt_add_left(l,b,Nat.mul(h,b),fit)

def high(+b: Nat,+h: Nat,+l: Nat,+word: {L.pow2(32n) == b : Nat},fit: N.lt(l,b),
    lo: N.le(L.pow2(52n),Nat.add(Nat.mul(h,b),l)),hi: N.lt(Nat.add(Nat.mul(h,b),l),L.pow2(53n))) ->
    N.le(L.pow2(16n),h) & N.lt(1n+h,b):
  +d = Nat.add(Nat.mul(h,b),l)
  +floor = L.pow2(16n)
  +top = L.pow2(21n)
  +small : N.le(Nat.mul(floor,b),d) = (%Powers.product_power(16n,32n,48n,floor,b,{==},{==},word) : N.le(_,d);
    N.le_trans(L.pow2(48n),L.pow2(52n),d,N.le_of_lt(L.pow2(48n),L.pow2(52n),Field.pow2_lt(48n,52n,{==})),lo))
  +large : N.lt(d,Nat.mul(top,b)) = (%Powers.product_power(21n,32n,53n,top,b,{==},{==},word) : N.lt(d,_); hi)
  +hfit = N.lt_of_mul_lt_mul_right(h,top,b,N.lt_of_le_of_lt(Nat.mul(h,b),d,Nat.mul(top,b),N.le_add_right(Nat.mul(h,b),l),large))
  (N.le_of_lt_succ(floor,h,N.lt_of_mul_lt_mul_right(floor,1n+h,b,
    N.lt_of_le_of_lt(Nat.mul(floor,b),d,Nat.mul(1n+h,b),small,ceiling(b,h,l,fit)))),
   N.lt_of_le_of_lt(1n+h,top,b,N.succ_le_of_lt(h,top,hfit),(%word : N.lt(top,_); Field.pow2_lt(21n,32n,{==}))))

def small(+b: Nat,+x: Nat,+h: Nat,+word: {L.pow2(32n) == b : Nat},fit: N.lt(x,b),+lo: N.le(L.pow2(16n),h)) ->
    N.le(1n+Nat.div(x,1n+h),h):
  +r = L.pow2(16n)
  +q = Nat.div(x,1n+h)
  +sq = Powers.product_power(16n,16n,32n,r,r,{==},{==},{==})
  +bound : N.le(b,Nat.mul(h,1n+h)) = (%word : N.le(_,Nat.mul(h,1n+h));
    %Equal.sym(Nat,L.pow2(32n),Nat.mul(r,r),sq) : N.le(_,Nat.mul(h,1n+h));
    N.le_trans(Nat.mul(r,r),Nat.mul(h,r),Nat.mul(h,1n+h),N.mul_le_mul_right(r,h,r,lo),
      N.mul_le_mul_left(r,1n+h,h,N.le_trans(r,h,1n+h,lo,N.le_of_lt(h,1n+h,N.lt_succ_self(h))))))
  N.succ_le_of_lt(q,h,N.lt_of_mul_lt_mul_right(q,h,1n+h,
    N.lt_of_le_of_lt(Nat.mul(q,1n+h),x,Nat.mul(h,1n+h),N.div_mul_le_self(x,1n+h),N.lt_of_lt_of_le(x,b,Nat.mul(h,1n+h),fit,bound))))

# q * D <= X < (q + 1) * (D + base) <= (q + 2) * D.
def bounds(+b: Nat,+u: Nat,+h: Nat,+q: Nat,+d: Nat,+x: Nat,
    +qeq: {q == Nat.div(u,1n+h) : Nat},+dl: N.le(Nat.mul(h,b),d),du: N.lt(d,Nat.mul(1n+h,b)),
    xl: N.le(Nat.mul(u,b),x),xu: N.lt(x,Nat.mul(1n+u,b)),room: N.le(1n+q,h)) ->
    N.le(Nat.mul(q,d),x) & N.lt(x,Nat.mul(2n+q,d)):
  +p = Nat.mul(1n+h,b)
  +a = Nat.mul(q,1n+h)
  +j : Nat = 1n+q
  +c = Nat.mul(j,1n+h)
  +low : N.le(a,u) = (%Equal.sym(Nat,q,Nat.div(u,1n+h),qeq) : N.le(Nat.mul(_,1n+h),u); N.div_mul_le_self(u,1n+h))
  +high : N.le(1n+u,c) = N.succ_le_of_lt(u,c,(%Equal.sym(Nat,q,Nat.div(u,1n+h),qeq) : N.lt(u,Nat.mul(1n+_,1n+h)); next(u,h)))
  +left = N.le_trans(Nat.mul(q,d),Nat.mul(q,p),x,N.mul_le_mul_left(d,p,q,N.le_of_lt(d,p,du)),
    (%N.mul_assoc(q,1n+h,b) : N.le(_,x); N.le_trans(Nat.mul(a,b),Nat.mul(u,b),x,N.mul_le_mul_right(a,u,b,low),xl)))
  +right : N.lt(x,Nat.mul(j,p)) = (%N.mul_assoc(j,1n+h,b) : N.lt(x,_);
    N.lt_of_lt_of_le(x,Nat.mul(1n+u,b),Nat.mul(c,b),xu,N.mul_le_mul_right(1n+u,c,b,high)))
  +extra : N.le(p,Nat.add(d,b)) = (%Equal.sym(Nat,p,Nat.add(Nat.mul(h,b),b),N.succ_mul(h,b)) : N.le(_,Nat.add(d,b)); N.add_le_add_right(Nat.mul(h,b),d,b,dl))
  +last : N.le(Nat.mul(j,Nat.add(d,b)),Nat.mul(2n+q,d)) =
    (%Equal.sym(Nat,Nat.mul(j,Nat.add(d,b)),Nat.add(Nat.mul(j,d),Nat.mul(j,b)),N.mul_add(j,d,b)) : N.le(_,Nat.mul(2n+q,d));
     %Equal.sym(Nat,Nat.mul(2n+q,d),Nat.add(Nat.mul(j,d),d),N.succ_mul(j,d)) : N.le(Nat.add(Nat.mul(j,d),Nat.mul(j,b)),_);
     N.add_le_add_left(Nat.mul(j,b),d,Nat.mul(j,d),N.le_trans(Nat.mul(j,b),Nat.mul(h,b),d,N.mul_le_mul_right(j,h,b,room),dl)))
  (left,N.lt_of_lt_of_le(x,Nat.mul(j,p),Nat.mul(2n+q,d),right,N.le_trans(Nat.mul(j,p),Nat.mul(j,Nat.add(d,b)),Nat.mul(2n+q,d),N.mul_le_mul_left(p,Nat.add(d,b),j,extra),last)))

def inc(+b: Nat,+h: U32,word: {L.pow2(32n) == b : Nat},fit: N.lt(1n+U32.to_nat(h),b)) -> {U32.to_nat(U32.add(h,1)) == 1n+U32.to_nat(h) : Nat}:
  +v = U32.to_nat(h)
  +eq = N.add_comm(v,1n)
  Equal.trans(Nat,U32.to_nat(U32.add(h,1)),Nat.add(v,1n),1n+v,
    Word.add_rank(h,1,1n,b,word,{==},D.lt_at(Nat.add(v,1n),1n+v,b,eq,fit)),eq)

def finish(+b: Nat,+q: Nat,+d: Nat,+x: Nat,fit: N.lt(1n+q,b),both: N.le(Nat.mul(q,d),x) & N.lt(x,Nat.mul(2n+q,d))) ->
    N.le(Nat.mul(q,d),x) & N.lt(x,Nat.mul(2n+q,d)) & N.lt(1n+q,b):
  (left,right) = both
  (left,right,fit)

def Bounds(+b: Nat,+x: Nat,+d: Nat,+q: Nat) -> Type:
  N.le(Nat.mul(q,d),x) & N.lt(x,Nat.mul(2n+q,d)) & N.lt(1n+q,b)

def at(+b: Nat,+a: U32,+c: U32,+h: U32,+l: U32,+word: {L.pow2(32n) == b : Nat},range: N.le(L.pow2(16n),U32.to_nat(h)) & N.lt(1n+U32.to_nat(h),b)) ->
    Bounds(b,W.rank(b,F.W2{a,c}),W.rank(b,F.W2{h,l}),U32.to_nat(F.div.estimate(F.W2{a,c},F.W2{h,l}))):
  (hl,hu) = range
  +u = U32.to_nat(a)
  +v = U32.to_nat(h)
  +n = U32.to_nat(l)
  +m = U32.to_nat(c)
  +k = U32.add(h,1)
  +q = U32.to_nat(U32.div(a,k))
  +e = inc(b,h,word,hu)
  +qe = Equal.trans(Nat,q,Nat.div(u,U32.to_nat(k)),Nat.div(u,1n+v),L.u32_div_nat(a,k,
    (%Equal.sym(Nat,U32.to_nat(k),1n+v,e) : N.lt(0n,_); {==})),Equal.cong(Nat,Nat,t => Nat.div(u,t),U32.to_nat(k),1n+v,e))
  +room : N.le(1n+q,v) = (%Equal.sym(Nat,q,Nat.div(u,1n+v),qe) : N.le(1n+_,v); small(b,u,v,word,(%word : N.lt(u,_); L.u32_to_nat_lt(a)),hl))
  finish(b,q,W.rank(b,F.W2{h,l}),W.rank(b,F.W2{a,c}),N.lt_of_le_of_lt(1n+q,v,b,room,(%word : N.lt(v,_); L.u32_to_nat_lt(h))),
    bounds(b,u,v,q,W.rank(b,F.W2{h,l}),W.rank(b,F.W2{a,c}),qe,N.le_add_right(Nat.mul(v,b),n),ceiling(b,v,n,(%word : N.lt(n,_); L.u32_to_nat_lt(l))),
      N.le_add_right(Nat.mul(u,b),m),ceiling(b,u,m,(%word : N.lt(m,_); L.u32_to_nat_lt(c))),room))

def fit(+b: Nat,+l: U32,word: {L.pow2(32n) == b : Nat}) -> N.lt(U32.to_nat(l),b):
  %word : N.lt(U32.to_nat(l),_)
  L.u32_to_nat_lt(l)

def range(+b: Nat,+h: Nat,+l: Nat,+d: Nat,+word: {L.pow2(32n) == b : Nat},lf: N.lt(l,b),
    +eq: {d == Nat.add(Nat.mul(h,b),l) : Nat},lo: N.le(L.pow2(52n),d),hi: N.lt(d,L.pow2(53n))) ->
    N.le(L.pow2(16n),h) & N.lt(1n+h,b):
  high(b,h,l,word,lf,(%eq : N.le(L.pow2(52n),_); lo),(%eq : N.lt(_,L.pow2(53n)); hi))

def exact(+b: Nat,x: F.W2,d: F.W2,+word: {L.pow2(32n) == b : Nat},lo: N.le(L.pow2(52n),W.rank(b,d)),hi: N.lt(W.rank(b,d),L.pow2(53n))) ->
    Bounds(b,W.rank(b,x),W.rank(b,d),U32.to_nat(F.div.estimate(x,d))):
  match x d:
    case F.W2{+a,+c} F.W2{+h,+l}:
      at(b,a,c,h,l,word,range(b,U32.to_nat(h),U32.to_nat(l),W.rank(b,F.W2{h,l}),word,fit(b,l,word),{==},lo,hi))
