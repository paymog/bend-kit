import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-fast-capacity-proof.bend as Cap
import ./decimal-retained-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-cache-product-interval-proof.bend as Weak
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def numerator_upper(+A: Nat,+scale: Nat,+raw: Nat,+D: Nat,+D_min: Nat,+A_max: Nat,+q_max: Nat,
    sp: N.lt(0n,scale),a_fit: N.lt(A,A_max),d_min: N.le(D_min,D),
    +bound: {Nat.mul(A_max,scale) == Nat.mul(q_max,D_min) : Nat},balance: {Nat.mul(A,scale) == raw : Nat}) ->
    N.lt(raw,Nat.mul(q_max,D)):
  +x = Nat.mul(A,scale)
  +hi = Nat.mul(q_max,D_min)
  +hi0 = Nat.mul(A_max,scale)
  +b = Strict.lt_right_at(x,hi0,hi,bound,Order.scale_strict(A,A_max,scale,sp,a_fit))
  +c = N.lt_of_lt_of_le(x,hi,Nat.mul(q_max,D),b,N.mul_le_mul_left(D_min,D,q_max,d_min))
  %balance : N.lt(_,Nat.mul(q_max,D))
  c

def upper(+q: Nat,+r: Nat,+d: Nat,+x: Nat,+cap: Nat,
    ledger: {Nat.add(Nat.mul(q,d),r) == x : Nat},bound: N.lt(x,Nat.mul(cap,d))) -> N.lt(q,cap):
  +u = Nat.mul(q,d)
  +le = Weak.le_right_at(u,Nat.add(u,r),x,ledger,N.le_add_right(u,r))
  N.lt_of_mul_lt_mul_right(q,cap,d,N.lt_of_le_of_lt(u,x,Nat.mul(cap,d),le,bound))

def before(+q: Nat,+r: Nat,+d: Nat,+x: Nat,+ledger: {Nat.add(Nat.mul(q,d),r) == x : Nat},fit: N.lt(r,d)) -> N.lt(x,Nat.mul(1n+q,d)):
  +p = Nat.mul(q,d)
  %ledger : N.lt(_,Nat.mul(1n+q,d))
  %Equal.sym(Nat,Nat.mul(1n+q,d),Nat.add(p,d),N.succ_mul(q,d)) : N.lt(Nat.add(p,r),_)
  N.add_lt_add_left(r,d,p,fit)

def lower_at(below: Bool,+q: Nat,+r: Nat,+d: Nat,+x: Nat,+scale: Nat,+lo: Nat,+d_max: Nat,
    +edge: {Nat.mul(lo,d_max) == scale : Nat},+test: {Nat.is_lt(q,lo) == below : Bool},lo_pos: N.lt(0n,lo),
    +ledger: {Nat.add(Nat.mul(q,d),r) == x : Nat},fit: N.lt(r,d),d_fit: N.lt(d,d_max),x_low: N.le(scale,x)) -> N.le(lo,q):
  match below:
    case False{}: N.le_of_not_lt(q,lo,test)
    case True{}:
      +a = Nat.mul(1n+q,d)
      +b = Nat.mul(lo,d)
      +c = Nat.mul(lo,d_max)
      +hi = N.lt_of_lt_of_le(x,a,b,before(q,r,d,x,ledger,fit),N.mul_le_mul_right(1n+q,lo,d,N.succ_le_of_lt(q,lo,test)))
      +strict = N.lt_trans(x,b,c,hi,
        (%N.mul_comm(d,lo) : N.lt(_,c);
         %N.mul_comm(d_max,lo) : N.lt(Nat.mul(d,lo),_); Order.scale_strict(d,d_max,lo,lo_pos,d_fit)))
      Empty.absurd(N.le(lo,q),N.lt_irrefl(x)(N.lt_of_lt_of_le(x,c,x,strict,Weak.le_left_at(c,scale,x,edge,x_low))))

type Bounds<-q: Nat> is Data:
  Bounds{low: N.le(L.pow2(63n),q),high: N.lt(q,L.pow2(117n))}

def assemble(+a: Nat,+d: Nat,+q: Nat,+r: Nat,+x: Nat,+scale: Nat,
    +relation: {Nat.mul(a,scale) == x : Nat},+ledger: {Nat.add(Nat.mul(q,d),r) == x : Nat},
    +pos: N.le(1n,a),a_fit: N.lt(a,L.pow2(53n)),d_low: N.le(L.pow2(52n),d),d_fit: N.lt(d,L.pow2(53n)),fit: N.lt(r,d),
    sp: N.lt(0n,scale),+scale_word: {L.pow2(116n) == scale : Nat},
    ceiling: {Nat.mul(L.pow2(53n),scale) == Nat.mul(L.pow2(117n),L.pow2(52n)) : Nat}) -> Bounds<q>:
  +low = L.pow2(63n)
  +v = L.pow2(53n)
  +k = Nat.mul(low,v)
  +prod = Cap.mul_power(63n,53n,116n,low,v,{==},{==},{==})
  +edge = Equal.trans(Nat,k,L.pow2(116n),scale,Equal.sym(Nat,L.pow2(116n),k,prod),scale_word)
  +lp = Field.pow2_pos(63n)
  +src : N.le(scale,x) = (%relation : N.le(scale,_);
    %N.one_mul(scale) : N.le(_,Nat.mul(a,scale)); N.mul_le_mul_right(1n,a,scale,pos))
  Bounds{lower_at(Nat.is_lt(q,low),q,r,d,x,scale,low,v,edge,{==},lp,ledger,fit,d_fit,src),
    upper(q,r,d,x,L.pow2(117n),ledger,numerator_upper(a,scale,x,d,L.pow2(52n),v,L.pow2(117n),sp,a_fit,d_low,ceiling,relation))}

def at(+base: Nat,+ma: F.W2,+den: F.W2,+words: F.W4,+r: Nat,+scale: Nat,+sp: {L.pow2(116n) == scale : Nat},
    +balanced: {Nat.add(Nat.mul(Q.rank(words,base),W.rank(base,den)),r) == Nat.mul(W.rank(base,ma),scale) : Nat},
    a_pos: N.le(1n,W.rank(base,ma)),a_fit: N.lt(W.rank(base,ma),L.pow2(53n)),d_low: N.le(L.pow2(52n),W.rank(base,den)),
    d_fit: N.lt(W.rank(base,den),L.pow2(53n)),fit: N.lt(r,W.rank(base,den))) -> Bounds<Q.rank(words,base)>:
  +n = L.pow2(53n)
  +m = L.pow2(52n)
  +p = L.pow2(117n)
  +v = Nat.mul(n,scale)
  +u = Nat.mul(p,m)
  +same = Equal.trans(Nat,v,L.pow2(169n),u,
    Equal.sym(Nat,L.pow2(169n),v,Cap.mul_power(53n,116n,169n,n,scale,{==},sp,{==})),
    Cap.mul_power(117n,52n,169n,p,m,{==},{==},{==}))
  assemble(W.rank(base,ma),W.rank(base,den),Q.rank(words,base),r,Nat.mul(W.rank(base,ma),scale),scale,{==},balanced,
    a_pos,a_fit,d_low,d_fit,fit,(%sp : N.lt(0n,_); Field.pow2_pos(116n)),sp,same)
