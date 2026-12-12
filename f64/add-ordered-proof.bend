import Base
import ./f64.bend as F
import ./add-native-align-proof.bend as Align
import ./add-aligned-proof.bend as A
import ./add-align-room-proof.bend as Room
import ./add-dyadic-proof.bend as Exact
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W
import ./decimal-wide-add-proof.bend as Wide
import ./decimal-limb-proof.bend as Big
import ./decimal-printer-offset-proof.bend as Offset
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scale_at(+base: Nat,+e: Nat,+m: F.W2) -> {Nat.mul(W.rank(Align.extend(m),base),L.pow2(e)) == Nat.mul(Nat.mul(W2.rank(base,m),L.pow2(e)),Nat.mul(base,base)) : Nat}:
  +a = W.rank(Align.extend(m),base)
  +q = W2.rank(base,m)
  +p = L.pow2(e)
  +b = Nat.mul(base,base)
  Equal.trans(Nat,Nat.mul(a,p),Nat.mul(Nat.mul(q,b),p),Nat.mul(Nat.mul(q,p),b),
    Equal.cong(Nat,Nat,u => Nat.mul(u,p),a,Nat.mul(q,b),Align.extended(base,m)),Big.product_order(q,b,p))

def scale_order(+base: Nat,+ea: Nat,+eb: Nat,+a: F.W2,+b: F.W2,order: N.le(Nat.mul(W2.rank(base,b),L.pow2(eb)),Nat.mul(W2.rank(base,a),L.pow2(ea)))) ->
    N.le(Nat.mul(W.rank(Align.extend(b),base),L.pow2(eb)),Nat.mul(W.rank(Align.extend(a),base),L.pow2(ea))):
  +l = Nat.mul(W.rank(Align.extend(b),base),L.pow2(eb))
  +u = Nat.mul(W.rank(Align.extend(a),base),L.pow2(ea))
  %Equal.sym(Nat,l,Nat.mul(Nat.mul(W2.rank(base,b),L.pow2(eb)),Nat.mul(base,base)),scale_at(base,eb,b)) : N.le(_,u)
  %Equal.sym(Nat,u,Nat.mul(Nat.mul(W2.rank(base,a),L.pow2(ea)),Nat.mul(base,base)),scale_at(base,ea,a)) : N.le(Nat.mul(Nat.mul(W2.rank(base,b),L.pow2(eb)),Nat.mul(base,base)),_)
  N.mul_le_mul_right(Nat.mul(W2.rank(base,b),L.pow2(eb)),Nat.mul(W2.rank(base,a),L.pow2(ea)),Nat.mul(base,base),order)

type Radix<-base: Nat,-maximum: Nat> is Data:
  Radix{word: {L.pow2(32n) == base : Nat},pos: N.lt(0n,base),block: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    spacing: N.lt(maximum,Nat.mul(base,base)),block_pos: N.lt(0n,Nat.mul(base,base)),
    sum: N.le(Nat.mul(Nat.add(maximum,maximum),Nat.mul(base,base)),Wide.capacity(base))}

def exact(+base: Nat,+maximum: Nat,+same: Bool,+s: U32,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,
    constants: Radix<base,maximum>,room: N.le(U32.to_nat(eb),U32.to_nat(ea)),ma_pos: N.lt(0n,W2.rank(base,ma)),
    high: N.lt(W2.rank(base,ma),maximum),+low: N.lt(W2.rank(base,mb),maximum),
    order: N.le(Nat.mul(W2.rank(base,mb),L.pow2(U32.to_nat(eb))),Nat.mul(W2.rank(base,ma),L.pow2(U32.to_nat(ea))))) ->
    A.Aligned<base,s,ea,L.pow2(U32.to_nat(U32.sub(ea,eb))),A.target(same,W.rank(Align.extend(ma),base),W.rank(Align.extend(mb),base),L.pow2(U32.to_nat(U32.sub(ea,eb)))),
      F.add.de(same,s,ea,ma,U32.sub(ea,eb),mb)>:
  Radix{word,pos,full,spacing,block_pos,sum} = constants
  +de = U32.sub(ea,eb)
  +d = U32.to_nat(de)
  +a = W.rank(Align.extend(ma),base)
  +b = W.rank(Align.extend(mb),base)
  +m = W2.rank(base,ma)
  +n = W2.rank(base,mb)
  +scale = Nat.mul(base,base)
  +ra = Align.extended(base,ma)
  +rb = Align.extended(base,mb)
  Align.exact(same,base,s,ea,de,ma,mb,64n,word,pos,full,
    Room.enough(m,n,a,scale,maximum,ma_pos,low,spacing,ra),
    Room.sum_bound(m,n,a,b,scale,maximum,Wide.capacity(base),high,low,block_pos,ra,rb,sum),
    Exact.ordered(a,b,U32.to_nat(ea),U32.to_nat(eb),d,Offset.difference(ea,eb,room),scale_order(base,U32.to_nat(ea),U32.to_nat(eb),ma,mb,order)))
