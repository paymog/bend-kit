import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-fast-width-proof.bend as Width
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-retained-proof.bend as Scale
import ./div-input-proof.bend as Index
import ./restoring-shift-proof.bend as Shift
import ../lemmas/word-arithmetic-proof.bend as Ring
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def msb(+w: F.W2,+g: Nat,+count: {U32.to_nat(Width.bits(w)) == 1n+g : Nat}) -> {U32.to_nat(F.W2.msb(w)) == g : Nat}:
  +a = F.W2.msb(w)
  +x = Width.bits(w)
  +s = U32.sub(x,1)
  +e = Ring.u32_add_sub(a,1)
  Equal.trans(Nat,U32.to_nat(a),U32.to_nat(s),g,Equal.cong(U32,Nat,U32.to_nat,a,s,Equal.sym(U32,s,a,e)),
    Equal.trans(Nat,U32.to_nat(s),Nat.sub(g,0n),g,Index.subtract_rank(x,1,1n+g,1n,count,{==},N.succ_le_succ(0n,g,N.zero_le(g))),N.sub_zero(g)))

def amount(+w: F.W2,+g: Nat,+num: {U32.to_nat(F.W2.msb(w)) == g : Nat},bound: N.le(g,52n)) ->
    {U32.to_nat(U32.sub(52,F.W2.msb(w))) == Nat.sub(52n,g) : Nat}:
  Index.subtract_rank(52,F.W2.msb(w),52n,g,{==},num,bound)

def product(+n: Nat,+k: Nat,+a: Nat,+b: Nat,sum: {Nat.add(a,b) == k : Nat},shift: {n == b : Nat}) ->
    {L.pow2(k) == Nat.mul(L.pow2(a),L.pow2(n)) : Nat}:
  %sum : {L.pow2(_) == Nat.mul(L.pow2(a),L.pow2(n)) : Nat}
  %Equal.sym(Nat,n,b,shift) : {L.pow2(Nat.add(a,b)) == Nat.mul(L.pow2(a),L.pow2(_)) : Nat}
  Field.pow2_add(a,b)

def interval(+v: Nat,+n: Nat,+g: Nat,+s: Nat,+rank: {n == s : Nat},+sum: {Nat.add(g,s) == 52n : Nat},
    lo: N.le(L.pow2(g),v),hi: N.lt(v,L.pow2(1n+g))) ->
    N.le(L.pow2(52n),Nat.mul(v,L.pow2(n))) & N.lt(Nat.mul(v,L.pow2(n)),L.pow2(53n)):
  +p = L.pow2(n)
  +x = Nat.mul(v,p)
  +e = product(n,52n,g,s,sum,rank)
  +f = product(n,53n,1n+g,s,(%Equal.sym(Nat,Nat.add(g,s),52n,sum) : {1n+_ == 53n : Nat}; {==}),rank)
  ((%Equal.sym(Nat,L.pow2(52n),Nat.mul(L.pow2(g),p),e) : N.le(_,x); N.mul_le_mul_right(L.pow2(g),v,p,lo)),
   (%Equal.sym(Nat,L.pow2(53n),Nat.mul(L.pow2(1n+g),p),f) : N.lt(x,_); Scale.scale_strict(v,L.pow2(1n+g),p,Field.pow2_pos(n),hi)))

type Normalized<-base: Nat,-w: F.W2> is Data:
  Normalized{shift: Nat,native: {U32.to_nat(U32.sub(52,F.W2.msb(w))) == shift : Nat},
    equation: {W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(w)),w)) == Nat.mul(W.rank(base,w),L.pow2(shift)) : Nat},
    fit: N.le(shift,52n),lower: N.le(L.pow2(52n),W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(w)),w))),
    upper: N.lt(W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(w)),w)),L.pow2(53n))}

def use_product(+base: Nat,+w: F.W2,+word: {L.pow2(32n) == base : Nat},+two: {L.pow2(64n) == Wide.square(base) : Nat},
    three: {L.pow2(96n) == Wide.cube(base) : Nat},+pos: N.lt(0n,base),+g: Nat,
    +rank: {U32.to_nat(U32.sub(52,F.W2.msb(w))) == Nat.sub(52n,g) : Nat},
    band: N.le(L.pow2(52n),Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(U32.sub(52,F.W2.msb(w)))))) &
      N.lt(Nat.mul(W.rank(base,w),L.pow2(U32.to_nat(U32.sub(52,F.W2.msb(w))))),L.pow2(53n))) -> Normalized<base,w>:
  (+low,+high) = band
  +k = U32.sub(52,F.W2.msb(w))
  +n = U32.to_nat(k)
  +s = Nat.sub(52n,g)
  +v = W.rank(base,w)
  +p = Nat.mul(v,L.pow2(n))
  +out = W.rank(base,F.div.norm(k,w))
  +room : N.lt(n,64n) = (%Equal.sym(Nat,n,s,rank) : N.lt(_,64n); N.lt_of_le_of_lt(s,52n,64n,N.sub_le(52n,g),{==}))
  +p_fit : N.lt(p,Wide.square(base)) =
    (%two : N.lt(p,_); N.lt_trans(p,L.pow2(53n),L.pow2(64n),high,Field.pow2_lt(53n,64n,{==})))
  +eq : {out == p : Nat} = Shift.exact(base,k,w,word,pos,two,three,room,p_fit)
  +product_eq : {out == Nat.mul(v,L.pow2(s)) : Nat} =
    (%rank : {out == Nat.mul(v,L.pow2(_)) : Nat}; eq)
  Normalized{s,rank,product_eq,N.sub_le(52n,g),
    (%Equal.sym(Nat,out,p,eq) : N.le(L.pow2(52n),_); low),
    (%Equal.sym(Nat,out,p,eq) : N.lt(_,L.pow2(53n)); high)}

def use_band(+base: Nat,+w: F.W2,+word: {L.pow2(32n) == base : Nat},two: {L.pow2(64n) == Wide.square(base) : Nat},
    three: {L.pow2(96n) == Wide.cube(base) : Nat},pos: N.lt(0n,base),width: Width.Width<base,w>) -> Normalized<base,w>:
  Width.Width{+g,count,fit,lo,hi} = width
  +k = U32.sub(52,F.W2.msb(w))
  +s = Nat.sub(52n,g)
  +bound : N.le(g,52n) = fit
  +rank = amount(w,g,msb(w,g,count),bound)
  +sum = Equal.trans(Nat,Nat.add(g,s),Nat.add(s,g),52n,N.add_comm(g,s),N.sub_add_cancel(52n,g,bound))
  use_product(base,w,word,two,three,pos,g,rank,interval(W.rank(base,w),U32.to_nat(k),g,s,rank,sum,lo,hi))

def exact(+base: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == base : Nat},two: {L.pow2(64n) == Wide.square(base) : Nat},
    three: {L.pow2(96n) == Wide.cube(base) : Nat},pos: N.lt(0n,base),hi: N.lt(U32.to_nat(h),L.pow2(21n)),
    nz: N.lt(0n,W.rank(base,F.W2{h,l}))) -> Normalized<base,F.W2{h,l}>:
  use_band(base,F.W2{h,l},word,two,three,pos,Width.route(U32.is_zero(h),h,l,base,word,hi,nz,{==}))
