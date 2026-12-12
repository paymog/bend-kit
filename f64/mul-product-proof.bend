import Base
import ./f64.bend as F
import ./decimal-add-proof.bend as Add
import ./decimal-mul-acc-proof.bend as Mul
import ./decimal-mul-word-proof.bend as Product
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-reader-left-fit-proof.bend as Shift
import ./decimal-retained-proof.bend as Retained
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-estimate-room-proof.bend as Pow
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def capacity(+w: Nat) -> Nat: Nat.mul(w,Nat.mul(Nat.mul(w,w),w))

def sig(+cap: Nat,+a: F.W2,+b: F.W2) -> Nat: Nat.mul(W2.rank(cap,a),W2.rank(cap,b))

def wide(a: F.W2,b: F.W2) -> F.W4:
  match a b:
    case F.W2{ah,al} F.W2{bh,bl}: F.mul.wide(ah,al,bh,bl)

def shifted(+a: F.W2,+b: F.W2) -> F.W4: F.W4.shl(wide(a,b),12)

def wide_rank(+half: Nat,+cap: Nat,a: F.W2,b: F.W2,radix: Add.Radix<half,cap>) ->
    {W4.rank(wide(a,b),cap) == sig(cap,a,b) : Nat}:
  match a b:
    case F.W2{ah,al} F.W2{bh,bl}: Mul.wide(half,cap,ah,al,bh,bl,radix)

def product_fit(+a: Nat,+b: Nat,+p: Nat,+q: Nat,+s: Nat,+block: Nat,
    al: N.lt(a,L.pow2(p)),bl: N.lt(b,L.pow2(p)),
    product: {Nat.add(p,p) == q : Nat},scaled: {Nat.add(q,12n) == s : Nat},cover: N.lt(s,128n),
    capacity_rank: {L.pow2(128n) == block : Nat}) -> N.lt(Nat.mul(Nat.mul(a,b),L.pow2(12n)),block):
  +ab = Nat.mul(a,b)
  +limit = Nat.mul(L.pow2(p),L.pow2(p))
  +z = L.pow2(12n)
  +l = Nat.mul(ab,z)
  +m = Nat.mul(L.pow2(q),z)
  +fit = Product.product_fit(a,b,L.pow2(p),al,bl)
  +wide = Cast.lt_right_at(ab,limit,L.pow2(q),Pow.split_power(p,p,q,product),fit)
  +scaled_lt = Retained.scale_strict(ab,L.pow2(q),z,Field.pow2_pos(12n),wide)
  +top = Cast.lt_right_at(l,m,L.pow2(s),Pow.split_power(q,12n,s,scaled),scaled_lt)
  Cast.lt_right_at(l,L.pow2(128n),block,capacity_rank,N.lt_trans(l,L.pow2(s),L.pow2(128n),top,Field.pow2_lt(s,128n,cover)))

def exact(+half: Nat,+cap: Nat,+a: F.W2,+b: F.W2,+radix: Add.Radix<half,cap>,
    fit: N.lt(Nat.mul(sig(cap,a,b),L.pow2(12n)),capacity(cap))) ->
    {W4.rank(shifted(a,b),cap) == Nat.mul(sig(cap,a,b),L.pow2(12n)) : Nat}:
  Add.Radix{_,word,_,_} = radix
  +w = wide(a,b)
  +r = W4.rank(w,cap)
  +s = sig(cap,a,b)
  +z = L.pow2(12n)
  +rank = Equal.cong(Nat,Nat,t => Nat.mul(t,z),r,s,wide_rank(half,cap,a,b,radix))
  +lim = capacity(cap)
  Equal.trans(Nat,W4.rank(shifted(a,b),cap),Nat.mul(r,z),Nat.mul(s,z),
    Shift.bits_only(cap,12,w,word,{==},(%Equal.sym(Nat,Nat.mul(r,z),Nat.mul(s,z),rank) : N.lt(_,lim); fit)),rank)

def native(+half: Nat,+cap: Nat,+a: F.W2,+b: F.W2,radix: Add.Radix<half,cap>,
    al: N.lt(W2.rank(cap,a),L.pow2(53n)),bl: N.lt(W2.rank(cap,b),L.pow2(53n)),size: {L.pow2(128n) == capacity(cap) : Nat}) ->
    {W4.rank(shifted(a,b),cap) == Nat.mul(sig(cap,a,b),L.pow2(12n)) : Nat}:
  exact(half,cap,a,b,radix,product_fit(W2.rank(cap,a),W2.rank(cap,b),53n,106n,118n,capacity(cap),al,bl,{==},{==},{==},size))
