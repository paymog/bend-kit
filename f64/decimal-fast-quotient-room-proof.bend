import Base
import ./f64.bend as F
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as W
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-printer-band-proof.bend as Index
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fit(h: Nat,+q: Nat,+base: Nat,split: N.le(Nat.mul(h,base),q),small: N.lt(Nat.mul(q,10n),Nat.mul(base,base)),width: N.lt(1n,base)) -> N.lt(1n+h,base):
  match h:
    case 0n: width
    case 1n+ +t:
      +a : Nat = 1n+t
      +b = Nat.mul(a,base)
      +c = Nat.mul(1n+a,base)
      +d = Nat.mul(2n,b)
      +u = Nat.mul(q,10n)
      +z = Nat.mul(base,base)
      +one = N.succ_le_succ(0n,t,N.zero_le(t))
      +ha = N.add_le_add_right(1n,a,a,one)
      +hc = Cell.le_right_at(c,Nat.mul(Nat.add(a,a),base),d,
        Equal.trans(Nat,Nat.mul(Nat.add(a,a),base),Nat.add(b,b),d,N.add_mul(a,a,base),
          Equal.sym(Nat,d,Nat.add(b,b),Equal.trans(Nat,d,Nat.add(b,Nat.mul(1n,b)),Nat.add(b,b),{==},Equal.cong(Nat,Nat,j => Nat.add(b,j),Nat.mul(1n,b),b,N.one_mul(b))))),
        N.mul_le_mul_right(1n+a,Nat.add(a,a),base,ha))
      +hd = N.le_trans(d,Nat.mul(10n,b),u,N.mul_le_mul_right(2n,10n,b,{==}),
        Cell.le_right_at(Nat.mul(10n,b),Nat.mul(10n,q),u,N.mul_comm(10n,q),Cell.times_right_le(b,q,10n,split)))
      N.lt_of_mul_lt_mul_right(1n+a,base,base,N.lt_of_le_of_lt(c,u,z,N.le_trans(c,d,u,hc,hd),small))

def from_rank(+base: Nat,w: F.W2,small: N.lt(Nat.mul(W.rank(base,w),10n),Nat.mul(base,base)),width: N.lt(1n,base)) -> Clamp.HighRoom(base,w):
  match w:
    case F.W2{+h,+l}: fit(U32.to_nat(h),W.rank(base,F.W2{h,l}),base,N.le_add_right(Nat.mul(U32.to_nat(h),base),U32.to_nat(l)),small,width)

def from_parts(+cap: Nat,+before: F.W2,+q: F.W2,+r: U32,+word: {L.pow2(32n) == cap : Nat},
    rank: {D.push(10n,W.rank(cap,q),U32.to_nat(r)) == W.rank(cap,before) : Nat}) -> Clamp.HighRoom(cap,q):
  +x = Nat.mul(W.rank(cap,q),10n)
  +a = D.push(10n,W.rank(cap,q),U32.to_nat(r))
  +b = W.rank(cap,before)
  +top = Nat.mul(cap,cap)
  from_rank(cap,q,N.lt_of_le_of_lt(x,a,top,N.le_add_right(x,U32.to_nat(r)),D.lt_at(a,b,top,rank,Digits.rank_top(cap,before,word))),Index.word_fit(1n,cap,word,{==}))
