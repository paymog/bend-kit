import Base
import ./f64.bend as F
import ./add-aligned-proof.bend as A
import ./add-align-bound-proof.bend as Bound
import ./decimal-quotient-word-proof.bend as W
import ./decimal-nearest-proof.bend as W2
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-wide-add-proof.bend as Sum
import ./decimal-restoring-proof.bend as Restore
import ./decimal-right-shift-proof.bend as Shift
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def extend(w: F.W2) -> F.W4:
  match w:
    case F.W2{a,b}: F.W4{a,b,0,0}

def extended(+base: Nat,w: F.W2) -> {W.rank(extend(w),base) == Nat.mul(W2.rank(base,w),Nat.mul(base,base)) : Nat}:
  match w:
    case F.W2{+a,+b}:
      +p = W2.rank(base,F.W2{a,b})
      +q = Nat.mul(p,Nat.mul(base,base))
      Equal.trans(Nat,W.rank(F.W4{a,b,0,0},base),Nat.add(q,W.push(base,0n,0n)),q,
        Whole.group_two(base,p,0n,0n),N.add_zero(q))

def headroom(+a: Nat,+b: Nat,+q: Nat,+d: Nat,+r: Nat,+cap: Nat,tail: {Nat.add(Nat.mul(q,d),r) == b : Nat},dp: N.lt(0n,d),
    fit: N.lt(Nat.add(a,b),cap)) -> N.lt(Nat.add(a,q),cap):
  +x = Nat.mul(q,d)
  +l = N.succ_le_of_lt(0n,d,dp)
  +q_le : N.le(q,x) = (%N.mul_one(q) : N.le(_,x); N.mul_le_mul_left(1n,d,q,l))
  +qb = N.le_trans(q,x,b,q_le,Bound.quotient_floor(q,d,r,b,tail))
  N.lt_of_le_of_lt(Nat.add(a,q),Nat.add(a,b),cap,N.add_le_add_left(q,b,a,qb),fit)

def AlignedResult(+same: Bool,+base: Nat,+s: U32,+e: U32,+k: Nat,+aa: F.W4,+b: Nat,r: F.W4 & Bool) -> Data:
  A.Aligned<base,s,e,L.pow2(k),A.target(same,W.rank(aa,base),b,L.pow2(k)),F.add.pair(same,s,e,aa,r)>

def shifted_at(+same: Bool,+base: Nat,+s: U32,+e: U32,+k: Nat,+scale: Nat,+n: Nat,+m: Nat,+aa: F.W4,+b: Nat,+q: F.W4,+lost: Bool,+rem: Nat,
    word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},
    +room: N.le(Nat.add(2n,m),W.rank(aa,base)),add_fit: N.lt(Nat.add(W.rank(aa,base),b),Sum.capacity(base)),+proper: N.le(b,Nat.mul(W.rank(aa,base),L.pow2(k))),
    +tail: {Nat.add(Nat.mul(W.rank(q,base),L.pow2(k)),rem) == b : Nat},+fit: N.lt(rem,L.pow2(k)),+loss: {lost == Nat.is_lt(0n,rem) : Bool}) ->
    AlignedResult(same,base,s,e,k,aa,b,(q,lost)):
  +d = L.pow2(k)
  +rank = W.rank(q,base)
  +a = W.rank(aa,base)
  +dp = Field.pow2_pos(k)
  +main = N.lt_of_lt_of_le(0n,2n+m,a,{==},room)
  A.selected(same,base,s,e,d,b,aa,q,lost,rem,word,pos,dp,main,headroom(a,b,rank,d,rem,Sum.capacity(base),tail,dp,add_fit),
    Bound.quotient_le(rank,d,rem,b,a,dp,tail,proper),proper,tail,fit,loss,
    p => Bound.margin(n,k,scale,m,rank,rem,a,b,full,pack,tail,fit,Equal.trans(Bool,Nat.is_lt(0n,rem),lost,True{},Equal.sym(Bool,lost,Nat.is_lt(0n,rem),loss),p),room))

def shifted_remainder(+same: Bool,+base: Nat,+s: U32,+e: U32,+k: Nat,+scale: Nat,+n: Nat,+m: Nat,+aa: F.W4,+b: Nat,+q: F.W4,+lost: Bool,+rem: Nat,
    word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},
    room: N.le(Nat.add(2n,m),W.rank(aa,base)),add_fit: N.lt(Nat.add(W.rank(aa,base),b),Sum.capacity(base)),proper: N.le(b,Nat.mul(W.rank(aa,base),L.pow2(k))),
    residue: {Nat.add(Nat.mul(W.rank(q,base),L.pow2(k)),rem) == b : Nat} &
      N.lt(rem,L.pow2(k)) & {lost == Nat.is_lt(0n,rem) : Bool}) -> AlignedResult(same,base,s,e,k,aa,b,(q,lost)):
  (tail,fit,loss) = residue
  shifted_at(same,base,s,e,k,scale,n,m,aa,b,q,lost,rem,word,pos,full,pack,room,add_fit,proper,tail,fit,loss)

def with_shift(+same: Bool,+base: Nat,+s: U32,+e: U32,+k: Nat,+scale: Nat,+n: Nat,+m: Nat,+aa: F.W4,+b: Nat,r: F.W4 & Bool,
    word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),full: {L.pow2(n) == scale : Nat},pack: {Nat.mul(m,scale) == b : Nat},
    room: N.le(Nat.add(2n,m),W.rank(aa,base)),add_fit: N.lt(Nat.add(W.rank(aa,base),b),Sum.capacity(base)),proper: N.le(b,Nat.mul(W.rank(aa,base),L.pow2(k))),
    shift: Restore.Restored(base,b,L.pow2(k),r)) -> AlignedResult(same,base,s,e,k,aa,b,r):
  (q,lost) = r
  (rem,certificate) = shift
  shifted_remainder(same,base,s,e,k,scale,n,m,aa,b,q,lost,rem,word,pos,full,pack,room,add_fit,proper,certificate)

def from_mantissas(+same: Bool,+base: Nat,+s: U32,+e: U32,+de: U32,+ma: F.W2,+mb: F.W2,+n: Nat,
    +word: {L.pow2(32n) == base : Nat},+pos: N.lt(0n,base),full: {L.pow2(n) == Nat.mul(base,base) : Nat},
    room: N.le(Nat.add(2n,W2.rank(base,mb)),W.rank(extend(ma),base)),add_fit: N.lt(Nat.add(W.rank(extend(ma),base),W.rank(extend(mb),base)),Sum.capacity(base)),
    proper: N.le(W.rank(extend(mb),base),Nat.mul(W.rank(extend(ma),base),L.pow2(U32.to_nat(de))))) ->
    AlignedResult(same,base,s,e,U32.to_nat(de),extend(ma),W.rank(extend(mb),base),F.W4.shr(extend(mb),de)):
  +v = extend(mb)
  +m = W2.rank(base,mb)
  +b = W.rank(v,base)
  with_shift(same,base,s,e,U32.to_nat(de),Nat.mul(base,base),n,m,extend(ma),b,F.W4.shr(v,de),word,pos,full,
    Equal.sym(Nat,b,Nat.mul(m,Nat.mul(base,base)),extended(base,mb)),room,add_fit,proper,Shift.exact(base,de,v,word,pos))

def exact(+same: Bool,+base: Nat,+s: U32,+e: U32,+de: U32,+ma: F.W2,+mb: F.W2,+n: Nat,
    word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),full: {L.pow2(n) == Nat.mul(base,base) : Nat},
    room: N.le(Nat.add(2n,W2.rank(base,mb)),W.rank(extend(ma),base)),add_fit: N.lt(Nat.add(W.rank(extend(ma),base),W.rank(extend(mb),base)),Sum.capacity(base)),
    proper: N.le(W.rank(extend(mb),base),Nat.mul(W.rank(extend(ma),base),L.pow2(U32.to_nat(de))))) ->
    A.Aligned<base,s,e,L.pow2(U32.to_nat(de)),A.target(same,W.rank(extend(ma),base),W.rank(extend(mb),base),L.pow2(U32.to_nat(de))),F.add.de(same,s,e,ma,de,mb)>:
  match ma mb:
    case F.W2{a,b} F.W2{c,d}: from_mantissas(same,base,s,e,de,F.W2{a,b},F.W2{c,d},n,word,pos,full,room,add_fit,proper)
