import Base
import ./f64.bend as F
import ./div-restoring-step-proof.bend as Step
import ./div-estimate-proof.bend as Estimate
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-retained-proof.bend as Scale
import ./decimal-add-proof.bend as Limbs
import ./restoring-shift-proof.bend as Shift
import ./decimal-reader-left-proof.bend as Left
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Format<-b: Nat,-radix: Nat,-d: Nat> is Data:
  Format{word: {L.pow2(32n) == b : Nat},pos: N.lt(0n,b),two: {L.pow2(64n) == Wide.square(b) : Nat},
    three: {L.pow2(96n) == Wide.cube(b) : Nat},limbs: Limbs.Radix<radix,b>,lo: N.le(L.pow2(52n),d),hi: N.lt(d,L.pow2(53n))}

def scale(+q: Nat,+d: Nat,+r: Nat,+n: Nat,+m: Nat,eq: {Nat.add(Nat.mul(q,d),r) == n : Nat}) ->
    {Nat.add(Nat.mul(Nat.mul(q,m),d),Nat.mul(r,m)) == Nat.mul(n,m) : Nat}:
  +p = Nat.mul(q,d)
  +s = Nat.mul(Nat.mul(q,m),d)
  +t = Nat.mul(p,m)
  +e = Equal.trans(Nat,s,Nat.mul(q,Nat.mul(m,d)),t,N.mul_assoc(q,m,d),
    Equal.trans(Nat,Nat.mul(q,Nat.mul(m,d)),Nat.mul(q,Nat.mul(d,m)),t,
      Equal.cong(Nat,Nat,k => Nat.mul(q,k),Nat.mul(m,d),Nat.mul(d,m),N.mul_comm(m,d)),N.mul_assoc_sym(q,d,m)))
  %Equal.sym(Nat,s,t,e) : {Nat.add(_,Nat.mul(r,m)) == Nat.mul(n,m) : Nat}
  %N.add_mul(p,r,m) : {_ == Nat.mul(n,m) : Nat}
  Equal.cong(Nat,Nat,k => Nat.mul(k,m),Nat.add(p,r),n,eq)

def shifted(+b: Nat,+radix: Nat,+d: F.W2,+r: F.W2,+q: F.W4,+k: U32,+n: Nat,+a: Nat,+x: Nat,
    fmt: Format<b,radix,W.rank(b,d)>,+fit: N.lt(n,Nat.mul(Wide.capacity(b),W.rank(b,d))),
    ledger: {Nat.add(Nat.mul(a,W.rank(b,d)),x) == n : Nat},+small: N.lt(x,Wide.square(b)),
    re: {W.rank(b,F.W2.shl(r,k)) == x : Nat},qe: {Q.rank(F.W4.shl(q,k),b) == a : Nat}) ->
    Step.State(b,W.rank(b,d),n,F.div.advance(F.Step{r,q},d,k)):
  Format{+word,_,_,_,limbs,lo,hi} = fmt
  +v = F.W2.shl(r,k)
  +z = F.W4.shl(q,k)
  +D = W.rank(b,d)
  +e = Equal.sym(Nat,W.rank(b,v),x,re)
  Step.digit(b,radix,d,v,n,z,F.div.estimate(v,d),word,limbs,fit,
    (%Equal.sym(Nat,Q.rank(z,b),a,qe) : {Nat.add(Nat.mul(_,D),W.rank(b,v)) == n : Nat};
     %e : {Nat.add(Nat.mul(a,D),_) == n : Nat}; ledger),
    (%e : N.lt(_,Wide.square(b)); small),Estimate.exact(b,v,d,word,lo,hi))

def rem_room(+b: Nat,+r: Nat,+k: Nat,two: {L.pow2(64n) == Wide.square(b) : Nat},small: N.lt(r,L.pow2(53n)),size: N.le(k,11n)) ->
    N.lt(Nat.mul(r,L.pow2(k)),Wide.square(b)):
  +n = Nat.add(53n,k)
  +m = L.pow2(k)
  +bound : N.le(n,64n) = N.add_le_add_left(k,11n,53n,size)
  +p : N.lt(Nat.mul(r,m),L.pow2(n)) = (%Equal.sym(Nat,L.pow2(n),Nat.mul(L.pow2(53n),m),Field.pow2_add(53n,k)) : N.lt(Nat.mul(r,m),_);
    Scale.scale_strict(r,L.pow2(53n),m,Field.pow2_pos(k),small))
  %two : N.lt(Nat.mul(r,m),_)
  N.lt_of_lt_of_le(Nat.mul(r,m),L.pow2(n),L.pow2(64n),p,Left.power_le(Nat.is_lt(n,64n),n,64n,{==},bound))

def step(+b: Nat,+radix: Nat,+d: F.W2,+r: F.W2,+q: F.W4,+k: U32,+n: Nat,+fmt: Format<b,radix,W.rank(b,d)>,
    +fit: N.lt(Nat.mul(n,L.pow2(U32.to_nat(k))),Nat.mul(Wide.capacity(b),W.rank(b,d))),
    ledger: {Nat.add(Nat.mul(Q.rank(q,b),W.rank(b,d)),W.rank(b,r)) == n : Nat},small: N.lt(W.rank(b,r),L.pow2(53n)),+size: N.le(U32.to_nat(k),11n)) ->
    Step.State(b,W.rank(b,d),Nat.mul(n,L.pow2(U32.to_nat(k))),F.div.advance(F.Step{r,q},d,k)):
  Format{+word,+pos,+two,+three,limbs,lo,hi} = fmt
  +m = L.pow2(U32.to_nat(k))
  +t = Nat.mul(n,m)
  +a = Nat.mul(Q.rank(q,b),m)
  +x = Nat.mul(W.rank(b,r),m)
  +eq = scale(Q.rank(q,b),W.rank(b,d),W.rank(b,r),n,m,ledger)
  +rf = rem_room(b,W.rank(b,r),U32.to_nat(k),two,small,size)
  +qf = Step.room(Wide.capacity(b),a,W.rank(b,d),x,t,eq,fit)
  shifted(b,radix,d,r,q,k,t,a,x,Format{word,pos,two,three,limbs,lo,hi},fit,eq,rf,
    Shift.exact(b,k,r,word,pos,two,three,N.lt_of_le_of_lt(U32.to_nat(k),11n,64n,size,{==}),rf),
    Wide.exact(b,k,q,word,N.lt_of_le_of_lt(U32.to_nat(k),11n,128n,size,{==}),pos,two,three,qf))
