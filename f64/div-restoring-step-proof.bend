import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-order-proof.bend as Order
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-wide-add-proof.bend as Add
import ./decimal-add-proof.bend as Limbs
import ./restoring-word-proof.bend as Word
import ./div-estimate-proof.bend as Estimate
import ./div-product-proof.bend as Product
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def State(+base: Nat,+divisor: Nat,+prefix: Nat,st: F.Step) -> Data:
  match st:
    case F.Step{+r,+q}:
      +Sigma<{Nat.add(Nat.mul(Q.rank(q,base),divisor),W.rank(base,r)) == prefix : Nat},_ => N.lt(W.rank(base,r),divisor)>

def balance(+q: Nat,+d: Nat,+x: Nat,+k: Nat,+r: Nat,+n: Nat,
    prev: {Nat.add(Nat.mul(q,d),x) == n : Nat},digit: {Nat.add(r,Nat.mul(k,d)) == x : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(q,k),d),r) == n : Nat}:
  +p = Nat.mul(q,d)
  +t = Nat.mul(k,d)
  %Equal.sym(Nat,Nat.mul(Nat.add(q,k),d),Nat.add(p,t),N.add_mul(q,k,d)) : {Nat.add(_,r) == n : Nat}
  %Equal.sym(Nat,Nat.add(Nat.add(p,t),r),Nat.add(p,Nat.add(t,r)),N.add_assoc(p,t,r)) : {_ == n : Nat}
  %Equal.sym(Nat,Nat.add(t,r),x,Equal.trans(Nat,Nat.add(t,r),Nat.add(r,t),x,N.add_comm(t,r),digit)) : {Nat.add(p,_) == n : Nat}
  prev

def room(+cap: Nat,+q: Nat,+d: Nat,+x: Nat,+n: Nat,eq: {Nat.add(Nat.mul(q,d),x) == n : Nat},fit: N.lt(n,Nat.mul(cap,d))) -> N.lt(q,cap):
  +p = Nat.mul(q,d)
  N.lt_of_mul_lt_mul_right(q,cap,d,N.lt_of_le_of_lt(p,n,Nat.mul(cap,d),(%eq : N.le(p,_); N.le_add_right(p,x)),fit))

def emit(+b: Nat,+d: Nat,+x: Nat,+n: Nat,+q: F.W4,+r: F.W2,+k: U32,word: {L.pow2(32n) == b : Nat},
    fit: N.lt(n,Nat.mul(Wide.capacity(b),d)),prev: {Nat.add(Nat.mul(Q.rank(q,b),d),x) == n : Nat},
    digit: {Nat.add(W.rank(b,r),Nat.mul(U32.to_nat(k),d)) == x : Nat},small: N.lt(W.rank(b,r),d)) ->
    State(b,d,n,F.Step{r,F.W4.add(q,F.W4{0,0,0,k})}):
  +s = Nat.add(Q.rank(q,b),U32.to_nat(k))
  +eq = balance(Q.rank(q,b),d,x,U32.to_nat(k),W.rank(b,r),n,prev,digit)
  +rank = Add.exact(b,q,F.W4{0,0,0,k},word,room(Wide.capacity(b),s,d,W.rank(b,r),n,eq,fit))
  ((%Equal.sym(Nat,Q.rank(F.W4.add(q,F.W4{0,0,0,k}),b),s,rank) : {Nat.add(Nat.mul(_,d),W.rank(b,r)) == n : Nat}; eq),small)

def bumped(+r: Nat,+s: Nat,+d: Nat,+q: Nat,+x: Nat,rem: {Nat.add(s,d) == r : Nat},eq: {Nat.add(r,Nat.mul(q,d)) == x : Nat}) ->
    {Nat.add(s,Nat.mul(1n+q,d)) == x : Nat}:
  +p = Nat.mul(q,d)
  +e = Equal.trans(Nat,Nat.mul(1n+q,d),Nat.add(p,d),Nat.add(d,p),N.succ_mul(q,d),N.add_comm(p,d))
  %Equal.sym(Nat,Nat.mul(1n+q,d),Nat.add(d,p),e) : {Nat.add(s,_) == x : Nat}
  %N.add_assoc(s,d,p) : {_ == x : Nat}
  %Equal.sym(Nat,Nat.add(s,d),r,rem) : {Nat.add(_,p) == x : Nat}
  eq

def corrected(+r: Nat,+q: Nat,+d: Nat,+x: Nat,eq: {Nat.add(r,Nat.mul(q,d)) == x : Nat},hi: N.lt(x,Nat.mul(1n+q,d))) -> N.lt(r,d):
  +p = Nat.mul(q,d)
  +e = Equal.trans(Nat,Nat.mul(1n+q,d),Nat.add(p,d),Nat.add(d,p),N.succ_mul(q,d),N.add_comm(p,d))
  N.lt_of_add_lt_add_right(r,d,p,(%Equal.sym(Nat,Nat.add(r,p),x,eq) : N.lt(_,Nat.add(d,p)); %e : N.lt(x,_); hi))

def choose(ge: Bool,+b: Nat,+d: F.W2,+x: Nat,+n: Nat,+q: F.W4,+r: F.W2,+k: U32,+word: {L.pow2(32n) == b : Nat},
    fit: N.lt(n,Nat.mul(Wide.capacity(b),W.rank(b,d))),prev: {Nat.add(Nat.mul(Q.rank(q,b),W.rank(b,d)),x) == n : Nat},
    eq: {Nat.add(W.rank(b,r),Nat.mul(U32.to_nat(k),W.rank(b,d))) == x : Nat},hi: N.lt(x,Nat.mul(2n+U32.to_nat(k),W.rank(b,d))),
    room: N.lt(1n+U32.to_nat(k),b),test: {Nat.is_le(W.rank(b,d),W.rank(b,r)) == ge : Bool}) ->
    State(b,W.rank(b,d),n,F.div.correct(ge,r,d,q,k)):
  match ge:
    case False{}: emit(b,W.rank(b,d),x,n,q,r,k,word,fit,prev,eq,N.lt_of_not_le(W.rank(b,d),W.rank(b,r),test))
    case True{}:
      +s = F.W2.sub(r,d)
      +v = U32.to_nat(k)
      +z = W.rank(b,d)
      +e = bumped(W.rank(b,r),W.rank(b,s),z,v,x,Word.subtract(b,r,d,word,test),eq)
      +j = U32.add(k,1)
      emit(b,z,x,n,q,s,j,word,fit,prev,(%Equal.sym(Nat,U32.to_nat(j),1n+v,Estimate.inc(b,k,word,room)) : {Nat.add(W.rank(b,s),Nat.mul(_,z)) == x : Nat}; e),
        corrected(W.rank(b,s),1n+v,z,x,e,hi))

def trial(+b: Nat,+d: F.W2,+x: F.W2,+n: Nat,+q: F.W4,+k: U32,+p: F.W2,+word: {L.pow2(32n) == b : Nat},
    fit: N.lt(n,Nat.mul(Wide.capacity(b),W.rank(b,d))),prev: {Nat.add(Nat.mul(Q.rank(q,b),W.rank(b,d)),W.rank(b,x)) == n : Nat},
    lo: N.le(Nat.mul(U32.to_nat(k),W.rank(b,d)),W.rank(b,x)),hi: N.lt(W.rank(b,x),Nat.mul(2n+U32.to_nat(k),W.rank(b,d))),
    room: N.lt(1n+U32.to_nat(k),b),+rank: {W.rank(b,p) == Nat.mul(U32.to_nat(k),W.rank(b,d)) : Nat}) ->
    State(b,W.rank(b,d),n,F.div.trial(F.W2.sub(x,p),d,q,k)):
  +r = F.W2.sub(x,p)
  +t = Nat.mul(U32.to_nat(k),W.rank(b,d))
  +le : N.le(W.rank(b,p),W.rank(b,x)) = (%Equal.sym(Nat,W.rank(b,p),t,rank) : N.le(_,W.rank(b,x)); lo)
  choose(F.W2.ge(r,d),b,d,W.rank(b,x),n,q,r,k,word,fit,prev,
    (%rank : {Nat.add(W.rank(b,r),_) == W.rank(b,x) : Nat}; Word.subtract(b,x,p,word,le)),hi,room,
    Equal.sym(Bool,F.W2.ge(r,d),Nat.is_le(W.rank(b,d),W.rank(b,r)),Order.ge(b,r,d,word)))

def digit(+b: Nat,+radix: Nat,+d: F.W2,+x: F.W2,+n: Nat,+q: F.W4,+k: U32,+word: {L.pow2(32n) == b : Nat},limbs: Limbs.Radix<radix,b>,
    fit: N.lt(n,Nat.mul(Wide.capacity(b),W.rank(b,d))),prev: {Nat.add(Nat.mul(Q.rank(q,b),W.rank(b,d)),W.rank(b,x)) == n : Nat},
    small: N.lt(W.rank(b,x),Nat.mul(b,b)),bounds: Estimate.Bounds(b,W.rank(b,x),W.rank(b,d),U32.to_nat(k))) ->
    State(b,W.rank(b,d),n,F.div.digit(x,d,q,k)):
  (+lo,hi,room) = bounds
  trial(b,d,x,n,q,k,F.div.times(k,d),word,fit,prev,lo,hi,room,
    Product.exact(b,radix,k,d,word,limbs,N.lt_of_le_of_lt(Nat.mul(U32.to_nat(k),W.rank(b,d)),W.rank(b,x),Nat.mul(b,b),lo,small)))
