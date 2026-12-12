import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-cache-product-interval-proof.bend as Order
import ./sqrt-midpoint-proof.bend as Mid
import ../bits/capacity-proof.bend as Powers
import ./decimal-fast-floor-proof.bend as Strict
import ./restoring-shift-proof.bend as Shift
import ./sqrt-stream-shift-proof.bend as Stream
import ./sqrt-loop-entry-proof.bend as Loop
import ./sqrt-loop-result-proof.bend as Result
import ./sqrt-loop-ledger-proof.bend as Ledger
import ./sqrt-restoring-math-proof.bend as Root
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def stream(+w: F.W2,+k: U32) -> F.W4: F.W4.shl(Shift.embed(w),k)

def exponent(+exp: U32) -> U32: U32.shrn(U32.add(exp,5119),1n)

def shift(+exp: U32) -> U32: U32.add(74,U32.and(U32.add(exp,1),1))

def shift_room(+x: Nat,+width: Nat,+k: Nat,+capacity: Nat,+cap: Nat,fit: N.lt(x,L.pow2(width)),
    len: N.le(Nat.add(width,k),capacity),size: {L.pow2(capacity) == cap : Nat}) -> N.lt(Nat.mul(x,L.pow2(k)),cap):
  +p = Nat.mul(L.pow2(width),L.pow2(k))
  +bound = L.pow2(Nat.add(width,k))
  +hi = L.pow2(capacity)
  +a = L.pow2(width)
  +s = L.pow2(k)
  +v = Nat.mul(x,s)
  +commuted = Mid.lt_left(v,Nat.mul(s,x),Nat.mul(s,a),N.mul_comm(x,s),Order.times_right_lt(x,a,s,Field.pow2_pos(k),fit))
  +strict = Strict.lt_right_at(v,Nat.mul(s,a),bound,
    Equal.trans(Nat,Nat.mul(s,a),p,bound,N.mul_comm(s,a),Equal.sym(Nat,bound,p,Field.pow2_add(width,k))),commuted)
  Strict.lt_right_at(Nat.mul(x,L.pow2(k)),hi,cap,size,
    N.lt_of_lt_of_le(Nat.mul(x,L.pow2(k)),bound,hi,strict,Powers.pow_le(Nat.add(width,k),capacity,len)))

def product_power(+a: Nat,+b: Nat,+c: Nat,+d: Nat,count: {Nat.add(a,b) == Nat.add(c,d) : Nat}) ->
    {Nat.mul(L.pow2(a),L.pow2(b)) == Nat.mul(L.pow2(c),L.pow2(d)) : Nat}:
  +left = L.pow2(Nat.add(a,b))
  +right = L.pow2(Nat.add(c,d))
  Equal.trans(Nat,Nat.mul(L.pow2(a),L.pow2(b)),left,Nat.mul(L.pow2(c),L.pow2(d)),
    Equal.sym(Nat,left,Nat.mul(L.pow2(a),L.pow2(b)),Field.pow2_add(a,b)),
    Equal.trans(Nat,left,right,Nat.mul(L.pow2(c),L.pow2(d)),Equal.cong(Nat,Nat,L.pow2,Nat.add(a,b),Nat.add(c,d),count),Field.pow2_add(c,d)))

def scaled_at(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+cap: Nat,+x: Nat,+s: Nat,rank: {s == Nat.mul(x,L.pow2(b)) : Nat},
    size: {L.pow2(d) == cap : Nat},count: {Nat.add(a,b) == Nat.add(c,d) : Nat}) ->
    {Nat.mul(L.pow2(a),s) == Nat.mul(Nat.mul(x,L.pow2(c)),cap) : Nat}:
  +p = L.pow2(a)
  +q = L.pow2(b)
  +r = L.pow2(c)
  +t = L.pow2(d)
  +split = product_power(a,b,c,d,count)
  +first = Equal.cong(Nat,Nat,z => Nat.mul(p,z),s,Nat.mul(x,q),rank)
  Equal.trans(Nat,Nat.mul(p,s),Nat.mul(p,Nat.mul(x,q)),Nat.mul(Nat.mul(x,r),cap),first,
    Equal.trans(Nat,Nat.mul(p,Nat.mul(x,q)),Nat.mul(x,Nat.mul(p,q)),Nat.mul(Nat.mul(x,r),cap),N.mul_left_comm(p,x,q),
      Equal.trans(Nat,Nat.mul(x,Nat.mul(p,q)),Nat.mul(x,Nat.mul(r,t)),Nat.mul(Nat.mul(x,r),cap),Equal.cong(Nat,Nat,z => Nat.mul(x,z),Nat.mul(p,q),Nat.mul(r,t),split),
        Equal.trans(Nat,Nat.mul(x,Nat.mul(r,t)),Nat.mul(Nat.mul(x,r),t),Nat.mul(Nat.mul(x,r),cap),N.mul_assoc_sym(x,r,t),
          Equal.cong(Nat,Nat,z => Nat.mul(Nat.mul(x,r),z),t,cap,size)))))

def shifted(+base: Nat,+w: F.W2,+k: U32,+word: {L.pow2(32n) == base : Nat},small: N.lt(U32.to_nat(k),128n),
    bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    fit: N.lt(Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(k))),Wide.capacity(base))) ->
    {Q.rank(stream(w,k),base) == Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(k))) : Nat}:
  +a = Q.rank(Shift.embed(w),base)
  +x = W.rank(base,w)
  +p = L.pow2(U32.to_nat(k))
  +eq = Equal.cong(Nat,Nat,z => Nat.mul(z,p),a,x,Shift.rank_embed(base,w))
  +inside : N.lt(Nat.mul(a,p),Wide.capacity(base)) = (%Equal.sym(Nat,Nat.mul(a,p),Nat.mul(x,p),eq) : N.lt(_,Wide.capacity(base)); fit)
  Equal.trans(Nat,Q.rank(stream(w,k),base),Nat.mul(a,p),Nat.mul(x,p),Wide.exact(base,k,Shift.embed(w),word,small,bp,two,three,inside),eq)

def run(+steps: Nat,+base: Nat,+half: Nat,+e: U32,+v: F.W2,+k: U32,+j: Nat,+width: Nat,
    +word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    sm: N.lt(U32.to_nat(k),128n),bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    fit: N.lt(Nat.mul(W.rank(base,v),L.pow2(U32.to_nat(k))),Wide.capacity(base)),
    pos: N.lt(0n,Stream.capacity(base)),size: {L.pow2(width) == Stream.capacity(base) : Nat},
    room: N.le(Ledger.width(steps,Root.quad(1n)),Nat.mul(half,base)),
    count: {Nat.add(Nat.double(steps),U32.to_nat(k)) == Nat.add(j,width) : Nat}) ->
    Result.Projected<base,e,Nat.mul(W.rank(base,v),L.pow2(j)),F.sqrt.go(steps,stream(v,k),Loop.start(),e)>:
  +w = stream(v,k)
  +x = W.rank(base,v)
  +n = Nat.mul(x,L.pow2(j))
  +rank = shifted(base,v,k,word,sm,bp,two,three,fit)
  Loop.at(steps,base,half,e,w,n,word,halfword,pos,room,
    scaled_at(Nat.double(steps),U32.to_nat(k),j,width,Stream.capacity(base),x,Q.rank(w,base),rank,size,count))
