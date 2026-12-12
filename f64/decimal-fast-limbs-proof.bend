import Base
import ./f64.bend as F
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-digits-proof.bend as Digits
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-div10-proof.bend as D
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Wide
import ./decimal-small-shift-proof.bend as Shift
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def low_at(+b: Nat,+h: Nat,+l: Nat,+n: Nat,+rank: {D.push(b,h,l) == n : Nat},fit: N.lt(n,b)) -> {l == n : Nat}:
  +p = Nat.mul(h,b)
  +lo = Cell.le_right_at(p,D.push(b,h,l),n,rank,N.le_add_right(p,l))
  +hfit = N.lt_of_mul_lt_mul_right(h,1n,b,Floor.lt_right_at(p,b,Nat.mul(1n,b),Equal.sym(Nat,Nat.mul(1n,b),b,N.one_mul(b)),N.lt_of_le_of_lt(p,n,b,lo,fit)))
  +eq = Digits.lt_one(h,hfit)
  Equal.trans(Nat,l,D.push(b,0n,l),n,{==},(%eq : {D.push(b,_,l) == n : Nat}; rank))

def low_group(+cap: Nat,w: F.W4,p: {Wide.rank(w,cap) == D.push(Product.block(cap),W.rank(cap,Product.two(w)),W.rank(cap,Product.tail(w))) : Nat}) ->
    {D.push(Product.block(cap),W.rank(cap,Product.two(w)),W.rank(cap,F.Fast.low(w))) == Wide.rank(w,cap) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      Equal.sym(Nat,Wide.rank(F.W4{a,b,c,d},cap),D.push(Product.block(cap),W.rank(cap,F.W2{a,b}),W.rank(cap,F.W2{c,d})),p)

def low_rank(+cap: Nat,+w: F.W4,fit: N.lt(Wide.rank(w,cap),Product.block(cap))) -> {W.rank(cap,F.Fast.low(w)) == Wide.rank(w,cap) : Nat}:
  low_at(Product.block(cap),W.rank(cap,Product.two(w)),W.rank(cap,F.Fast.low(w)),Wide.rank(w,cap),
    low_group(cap,w,Product.at_block(cap,w)),fit)

def limbs_at(+h: U32,+l: U32) -> {F.Fast.low(F.W4.shl(F.W4{0,0,h,l},2)) == F.W2.shl(F.W2{h,l},2) : F.W2}:
  {==}

def scaled_at(+cap: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == cap : Nat},fit: N.lt(Nat.mul(W.rank(cap,F.W2{h,l}),4n),Product.block(cap))) ->
    {W.rank(cap,F.W2.shl(F.W2{h,l},2)) == Nat.mul(W.rank(cap,F.W2{h,l}),4n) : Nat}:
  +f : F.W2 = F.W2{h,l}
  +v : F.W4 = F.W4{0,0,h,l}
  +w = F.W4.shl(v,2)
  +n = Nat.mul(W.rank(cap,f),4n)
  +r = Equal.trans(Nat,Wide.rank(w,cap),Nat.mul(Wide.rank(v,cap),4n),n,
    Shift.nonzero_left(2,cap,0,0,h,l,{==},{==},word,{==}),
    Equal.cong(Nat,Nat,j => Nat.mul(j,4n),Wide.rank(v,cap),W.rank(cap,f),Product.placed(cap,f)))
  Equal.trans(Nat,W.rank(cap,F.W2.shl(f,2)),W.rank(cap,F.Fast.low(w)),n,
    Equal.cong(F.W2,Nat,j => W.rank(cap,j),F.W2.shl(f,2),F.Fast.low(w),Equal.sym(F.W2,F.Fast.low(w),F.W2.shl(f,2),limbs_at(h,l))),
    Equal.trans(Nat,W.rank(cap,F.Fast.low(w)),Wide.rank(w,cap),n,low_rank(cap,w,D.lt_at(Wide.rank(w,cap),n,Product.block(cap),r,fit)),r))

def scaled(+cap: Nat,f: F.W2,word: {L.pow2(32n) == cap : Nat},fit: N.lt(Nat.mul(W.rank(cap,f),4n),Product.block(cap))) ->
    {W.rank(cap,F.W2.shl(f,2)) == Nat.mul(W.rank(cap,f),4n) : Nat}:
  match f:
    case F.W2{h,l}: scaled_at(cap,h,l,word,fit)
