import Base
import ./f64.bend as F
import ./decimal-limb-proof.bend as Big
import ./decimal-reader-left-fit-proof.bend as Fit
import ./decimal-reader-left-head-proof.bend as Head
import ./decimal-reader-left-slides-proof.bend as Slides
import ./decimal-quotient-word-proof.bend as W
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-small-shift-proof.bend as Small
import ./decimal-right-shift-proof.bend as Right
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def square(+base: Nat) -> Nat: Nat.mul(base,base)
def cube(+base: Nat) -> Nat: Nat.mul(square(base),base)
def capacity(+base: Nat) -> Nat: Nat.mul(base,cube(base))

def capacity_at(+base: Nat) -> {capacity(base) == Nat.mul(square(base),square(base)) : Nat}:
  +b = square(base)
  +c = cube(base)
  Equal.trans(Nat,capacity(base),Nat.mul(c,base),Nat.mul(b,b),N.mul_comm(base,c),N.mul_assoc(b,base,base))

def power_at(+g: Nat,+r: Nat,+n: Nat,+p: Nat,words: {L.pow2(g) == p : Nat},count: {Nat.add(g,r) == n : Nat}) ->
    {Nat.mul(p,L.pow2(r)) == L.pow2(n) : Nat}:
  Equal.trans(Nat,Nat.mul(p,L.pow2(r)),L.pow2(Nat.add(g,r)),L.pow2(n),
    (%words : {Nat.mul(_,L.pow2(r)) == L.pow2(Nat.add(g,r)) : Nat}; Equal.sym(Nat,L.pow2(Nat.add(g,r)),Nat.mul(L.pow2(g),L.pow2(r)),Field.pow2_add(g,r))),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(g,r),n,count))

def prefix(+w: Nat,+p: Nat,+r: Nat,+total: Nat,+bound: Nat,+cap: Nat,
    power: {Nat.mul(p,L.pow2(r)) == total : Nat},cut: {cap == Nat.mul(bound,p) : Nat},fit: N.lt(Nat.mul(w,total),cap)) -> N.lt(w,bound):
  +x = L.pow2(r)
  +v = Nat.mul(w,p)
  +z = Nat.mul(v,x)
  +ceil = Nat.mul(bound,p)
  +one = N.succ_le_of_lt(0n,x,Field.pow2_pos(r))
  +le : N.le(v,z) = (%N.mul_one(v) : N.le(_,z); N.mul_le_mul_left(1n,x,v,one))
  +ok : N.lt(z,ceil) = (
    %cut : N.lt(z,_);
    %Equal.sym(Nat,z,Nat.mul(w,Nat.mul(p,x)),N.mul_assoc(w,p,x)) : N.lt(_,cap);
    %Equal.sym(Nat,Nat.mul(p,x),total,power) : N.lt(Nat.mul(w,_),cap);
    fit)
  N.lt_of_mul_lt_mul_right(w,bound,p,N.lt_of_le_of_lt(v,z,ceil,le,ok))

def stage(+base: Nat,+r: U32,+n: Nat,+p: Nat,+w: F.W4,+slide: F.W4,
    word: {L.pow2(32n) == base : Nat},size: N.lt(U32.to_nat(r),32n),
    factors: {Nat.mul(p,L.pow2(U32.to_nat(r))) == L.pow2(n) : Nat},
    moved: {W.rank(slide,base) == Nat.mul(W.rank(w,base),p) : Nat},fit: N.lt(Nat.mul(W.rank(w,base),L.pow2(n)),capacity(base))) ->
    {W.rank(F.W4.shl.bits(r,slide),base) == Nat.mul(W.rank(w,base),L.pow2(n)) : Nat}:
  +a = W.rank(w,base)
  +b = W.rank(slide,base)
  +q = L.pow2(U32.to_nat(r))
  +v = Nat.mul(b,q)
  +target = Nat.mul(a,L.pow2(n))
  +eq = Equal.trans(Nat,v,Nat.mul(Nat.mul(a,p),q),target,Equal.cong(Nat,Nat,x => Nat.mul(x,q),b,Nat.mul(a,p),moved),
    Equal.trans(Nat,Nat.mul(Nat.mul(a,p),q),Nat.mul(a,Nat.mul(p,q)),target,N.mul_assoc(a,p,q),
      Equal.cong(Nat,Nat,x => Nat.mul(a,x),Nat.mul(p,q),L.pow2(n),factors)))
  Equal.trans(Nat,W.rank(F.W4.shl.bits(r,slide),base),v,target,
    Fit.bits_only(base,r,slide,word,size,(%Equal.sym(Nat,v,target,eq) : N.lt(_,capacity(base)); fit)),eq)

def slide1(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,zero: {a == 0 : U32}) ->
    {W.rank(F.W4.slide1(F.W4{a,b,c,d}),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),base) : Nat}:
  %Equal.sym(U32,a,0,zero) : {W.rank(F.W4.slide1(F.W4{_,b,c,d}),base) == Nat.mul(W.rank(F.W4{_,b,c,d},base),base) : Nat}
  Whole.slide_one(base,b,c,d)

def slide2(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,za: {a == 0 : U32},zb: {b == 0 : U32}) ->
    {W.rank(F.W4.slide2(F.W4{a,b,c,d}),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),square(base)) : Nat}:
  %Equal.sym(U32,a,0,za) : {W.rank(F.W4.slide2(F.W4{_,b,c,d}),base) == Nat.mul(W.rank(F.W4{_,b,c,d},base),square(base)) : Nat}
  %Equal.sym(U32,b,0,zb) : {W.rank(F.W4.slide2(F.W4{0,_,c,d}),base) == Nat.mul(W.rank(F.W4{0,_,c,d},base),square(base)) : Nat}
  Slides.two(base,c,d)

def slide3(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,za: {a == 0 : U32},zb: {b == 0 : U32},zc: {c == 0 : U32}) ->
    {W.rank(F.W4.slide3(F.W4{a,b,c,d}),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),cube(base)) : Nat}:
  %Equal.sym(U32,a,0,za) : {W.rank(F.W4.slide3(F.W4{_,b,c,d}),base) == Nat.mul(W.rank(F.W4{_,b,c,d},base),cube(base)) : Nat}
  %Equal.sym(U32,b,0,zb) : {W.rank(F.W4.slide3(F.W4{0,_,c,d}),base) == Nat.mul(W.rank(F.W4{0,_,c,d},base),cube(base)) : Nat}
  %Equal.sym(U32,c,0,zc) : {W.rank(F.W4.slide3(F.W4{0,0,_,d}),base) == Nat.mul(W.rank(F.W4{0,0,_,d},base),cube(base)) : Nat}
  Slides.three(base,d)

def first2(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,+one: N.le(1n,base),known: N.lt(W.rank(F.W4{a,b,c,d},base),square(base))) ->
    {a == 0 : U32}:
  +s = square(base)
  +v = W.rank(F.W4{a,b,c,d},base)
  +room : N.le(s,cube(base)) = (%N.mul_one(s) : N.le(_,cube(base)); N.mul_le_mul_left(1n,base,s,one))
  Head.one(base,a,b,c,d,N.lt_of_lt_of_le(v,s,cube(base),known,room))

def second(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,za: {a == 0 : U32},known: N.lt(W.rank(F.W4{a,b,c,d},base),square(base))) -> {b == 0 : U32}:
  Head.two(base,b,c,d,(%za : N.lt(W.rank(F.W4{_,b,c,d},base),square(base)); known))

def third(+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,za: {a == 0 : U32},zb: {b == 0 : U32},known: N.lt(W.rank(F.W4{a,b,c,d},base),base)) -> {c == 0 : U32}:
  Head.three(base,c,d,(%za : N.lt(W.rank(F.W4{_,0,c,d},base),base); %zb : N.lt(W.rank(F.W4{a,_,c,d},base),base); known))

def zero_slot(+base: Nat,+r: U32,+w: F.W4,+n: Nat,word: {L.pow2(32n) == base : Nat},size: N.lt(U32.to_nat(r),32n),
    +count: {U32.to_nat(r) == n : Nat},fit: N.lt(Nat.mul(W.rank(w,base),L.pow2(n)),capacity(base))) ->
    {W.rank(F.W4.shl.limbs(0n,r,w),base) == Nat.mul(W.rank(w,base),L.pow2(n)) : Nat}:
  %count : {W.rank(F.W4.shl.limbs(0n,r,w),base) == Nat.mul(W.rank(w,base),L.pow2(_)) : Nat}
  Fit.bits_only(base,r,w,word,size,(%Equal.sym(Nat,U32.to_nat(r),n,count) : N.lt(Nat.mul(W.rank(w,base),L.pow2(_)),capacity(base)); fit))

def moved_slot(+base: Nat,+r: U32,+n: Nat,+p: Nat,+k: Nat,+w: F.W4,+slide: F.W4,
    word: {L.pow2(32n) == base : Nat},size: N.lt(U32.to_nat(r),32n),
    shape: {F.W4.shl.limbs(k,r,w) == F.W4.shl.bits(r,slide) : F.W4},
    factors: {Nat.mul(p,L.pow2(U32.to_nat(r))) == L.pow2(n) : Nat},
    moved: {W.rank(slide,base) == Nat.mul(W.rank(w,base),p) : Nat},fit: N.lt(Nat.mul(W.rank(w,base),L.pow2(n)),capacity(base))) ->
    {W.rank(F.W4.shl.limbs(k,r,w),base) == Nat.mul(W.rank(w,base),L.pow2(n)) : Nat}:
  %Equal.sym(F.W4,F.W4.shl.limbs(k,r,w),F.W4.shl.bits(r,slide),shape) :
    {W.rank(_,base) == Nat.mul(W.rank(w,base),L.pow2(n)) : Nat}
  stage(base,r,n,p,w,slide,word,size,factors,moved,fit)

def across(q: Nat,+r: U32,+n: Nat,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,
    +word: {L.pow2(32n) == base : Nat},size: N.lt(U32.to_nat(r),32n),small: N.lt(q,4n),
    bp: N.lt(0n,base),two: {L.pow2(64n) == square(base) : Nat},three: {L.pow2(96n) == cube(base) : Nat},
    +count: {Nat.add(Nat.mul(q,32n),U32.to_nat(r)) == n : Nat},
    +fit: N.lt(Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(n)),capacity(base))) ->
    {W.rank(F.W4.shl.limbs(q,r,F.W4{a,b,c,d}),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(n)) : Nat}:
  match q:
    case 0n:
      zero_slot(base,r,F.W4{a,b,c,d},n,word,size,count,fit)
    case 1n:
      +w : F.W4 = F.W4{a,b,c,d}
      +v = W.rank(w,base)
      +rn = U32.to_nat(r)
      +cap = capacity(base)
      +p = L.pow2(n)
      +factors : {Nat.mul(base,L.pow2(rn)) == p : Nat} = power_at(32n,rn,n,base,word,count)
      known : N.lt(v,cube(base)) = prefix(v,base,rn,p,cube(base),cap,factors,N.mul_comm(base,cube(base)),fit)
      moved : {W.rank(F.W4.slide1(w),base) == Nat.mul(v,base) : Nat} = slide1(base,a,b,c,d,Head.one(base,a,b,c,d,known))
      moved_slot(base,r,n,base,1n,w,F.W4.slide1(w),word,size,{==},factors,moved,fit)
    case 2n:
      +w : F.W4 = F.W4{a,b,c,d}
      +v = W.rank(w,base)
      +rn = U32.to_nat(r)
      +cap = capacity(base)
      +s = square(base)
      +factors : {Nat.mul(s,L.pow2(rn)) == L.pow2(n) : Nat} = power_at(64n,rn,n,s,two,count)
      +known = prefix(v,s,rn,L.pow2(n),s,cap,factors,capacity_at(base),fit)
      +za = first2(base,a,b,c,d,N.succ_le_of_lt(0n,base,bp),known)
      +zb = second(base,a,b,c,d,za,known)
      moved_slot(base,r,n,s,2n,w,F.W4.slide2(w),word,size,{==},factors,slide2(base,a,b,c,d,za,zb),fit)
    case 3n:
      +w : F.W4 = F.W4{a,b,c,d}
      +v = W.rank(w,base)
      +rn = U32.to_nat(r)
      +cap = capacity(base)
      +s = cube(base)
      +factors : {Nat.mul(s,L.pow2(rn)) == L.pow2(n) : Nat} = power_at(96n,rn,n,s,three,count)
      +known = prefix(v,s,rn,L.pow2(n),base,cap,factors,{==},fit)
      +one = N.succ_le_of_lt(0n,base,bp)
      +more : N.le(base,square(base)) = (%N.mul_one(base) : N.le(_,square(base)); N.mul_le_mul_left(1n,base,base,one))
      +low = N.lt_of_lt_of_le(v,base,square(base),known,more)
      +za = first2(base,a,b,c,d,one,low)
      +zb = second(base,a,b,c,d,za,low)
      +zc = third(base,a,b,c,d,za,zb,known)
      moved_slot(base,r,n,s,3n,w,F.W4.slide3(w),word,size,{==},factors,slide3(base,a,b,c,d,za,zb,zc),fit)
    case 4n+j:
      +w : F.W4 = F.W4{a,b,c,d}
      +v = W.rank(w,base)
      Empty.absurd({W.rank(F.W4.shl.limbs(4n+j,r,w),base) == Nat.mul(v,L.pow2(n)) : Nat},N.lt_zero(j)(small))

def exact(+base: Nat,+k: U32,w: F.W4,+word: {L.pow2(32n) == base : Nat},+small: N.lt(U32.to_nat(k),128n),
    bp: N.lt(0n,base),two: {L.pow2(64n) == square(base) : Nat},three: {L.pow2(96n) == cube(base) : Nat},
    fit: N.lt(Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))),capacity(base))) ->
    {W.rank(F.W4.shl(w,k),base) == Nat.mul(W.rank(w,base),L.pow2(U32.to_nat(k))) : Nat}:
  match w:
    case F.W4{+a,+b,+c,+d}:
      +p : F.W4 = F.W4{a,b,c,d}
      +q = U32.to_nat(U32.shrn(k,5n))
      +r = U32.and(k,31)
      +v = Nat.mul(W.rank(p,base),L.pow2(U32.to_nat(k)))
      %Equal.sym(Bool,U32.is_ge(k,128),False{},Small.word_not_ge(k,128,Small.word_lt(k,128,128n,{==},small))) : {W.rank(F.W4.shl.wide(_,k,p),base) == v : Nat}
      across(q,r,U32.to_nat(k),base,a,b,c,d,word,Big.low_bound(k,5,5n,31,{==},{==}),Right.limb_count(k,small),bp,two,three,Right.count(k),fit)
