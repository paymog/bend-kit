import Base
import ./f64.bend as F
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-reader-fast-product-width-proof.bend as Width
import ./decimal-reader-fast-scale-proof.bend as Scale
import ./decimal-reader-fast-join-proof.bend as Join
import ./decimal-reader-fast-interval-proof.bend as Interval
import ./decimal-reader-fast-accept-proof.bend as Accept
import ./decimal-wide-add-proof.bend as Add
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-quotient-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def bumped(+base: Nat,+w: F.W4,word: {L.pow2(32n) == base : Nat},room: N.lt(Nat.add(W.rank(w,base),2n),Add.capacity(base))) ->
    {W.rank(F.W4.add(w,F.W4{0,0,0,2}),base) == Nat.add(W.rank(w,base),2n) : Nat}:
  +y : F.W4 = F.W4{0,0,0,2}
  +r = W.rank(w,base)
  +s = W.rank(y,base)
  +two : {s == 2n : Nat} = Whole.rank1(base,2)
  +sum = Equal.cong(Nat,Nat,j => Nat.add(r,j),s,2n,two)
  Equal.trans(Nat,W.rank(F.W4.add(w,y),base),Nat.add(r,s),Nat.add(r,2n),
    Add.exact(base,w,y,word,(%Equal.sym(Nat,Nat.add(r,s),Nat.add(r,2n),sum) : N.lt(_,Add.capacity(base)); room)),sum)

def step(+lo: Nat,+hi: Nat,+unit: Nat,rank: {hi == Nat.add(lo,2n) : Nat}) ->
    {Nat.add(Nat.mul(lo,unit),Nat.mul(2n,unit)) == Nat.mul(hi,unit) : Nat}:
  %Equal.sym(Nat,hi,Nat.add(lo,2n),rank) : {Nat.add(Nat.mul(lo,unit),Nat.mul(2n,unit)) == Nat.mul(_,unit) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(lo,2n),unit),Nat.add(Nat.mul(lo,unit),Nat.mul(2n,unit)),N.add_mul(lo,2n,unit))

def enclosed(+base: Nat,+w: F.W4,+hi: Nat,+n: Nat,+d: Nat,+coef: Nat,+point: Nat,+unit: Nat,+scale: Nat,+factor: Nat,
    +lo: N.le(Cell.low(Product.block(base),W.rank(w,base),d),Nat.mul(coef,n)),up: N.lt(Nat.mul(coef,n),Cell.high(Product.block(base),W.rank(w,base),d)),
    +rank: {hi == Nat.add(W.rank(w,base),2n) : Nat},factor_pos: N.lt(0n,factor),
    value: {Nat.mul(Nat.mul(coef,n),scale) == Nat.mul(point,factor) : Nat},
    stride: {Nat.mul(Nat.mul(Product.block(base),d),scale) == Nat.mul(unit,factor) : Nat}) ->
    N.le(Nat.mul(W.rank(w,base),unit),point) & N.le(point,Nat.mul(hi,unit)):
  +r = W.rank(w,base)
  +b = Product.block(base)
  +v = Nat.mul(coef,n)
  +outer = Nat.mul(b,d)
  +a : N.le(Nat.mul(r,outer),v) = (%N.mul_assoc(r,b,d) : N.le(_,v); lo)
  +h = Nat.add(r,2n)
  +u : N.le(v,Nat.mul(hi,outer)) = (
    %Equal.sym(Nat,hi,h,rank) : N.le(v,Nat.mul(_,outer));
    %N.mul_assoc(h,b,d) : N.le(v,_);
    %N.add_comm(2n,r) : N.le(v,Nat.mul(Nat.mul(_,b),d));
    N.le_of_lt(v,Cell.high(b,r,d),up))
  Scale.transported(r,hi,b,coef,n,d,scale,point,unit,factor,factor_pos,value,stride,(a,u))

def joined(+base: Nat,+s: U32,+e: U32,+w: F.W4,+flag: Bool,+goal: F.F64,
    +factor: Nat,+unit: Nat,+point: Nat,+even: Bool,+m: Nat,+c: Nat,+mm: Nat,+mp: Nat,
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),center: {c == Nat.mul(Nat.double(m),mp) : Nat},
    inside: Interval.Resident(even,c,mm,mp,point),nz: {F.F64.is_zero(goal) == False{} : Bool},
    round_lo: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(w,base),unit)) -> {F.under(s,e,w,False{}) == goal : F.F64},
    round_hi: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit)) ->
      {F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}) == goal : F.F64},
    room: N.le(Nat.mul(2n,factor),W.rank(w,base)),rank: {W.rank(F.W4.add(w,F.W4{0,0,0,2}),base) == Nat.add(W.rank(w,base),2n) : Nat},
    enclosure: N.le(Nat.mul(W.rank(w,base),unit),point) & N.le(point,Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit))) ->
    Accept.Accepted<F.Fast.read.round(s,e,F.Cached{w,flag}),goal>:
  (a,b) = enclosure
  +r = W.rank(w,base)
  +h = W.rank(F.W4.add(w,F.W4{0,0,0,2}),base)
  Join.exact(s,e,w,flag,goal,base,even,m,factor,c,mm,mp,point,unit,width,pos,center,room,a,b,step(r,h,unit,rank),inside,nz,round_lo,round_hi)

def accepted(+base: Nat,+s: U32,+e: U32,+w: F.W4,+flag: Bool,+goal: F.F64,+coef: Nat,+n: Nat,+d: Nat,
    +k: Nat,+scale: Nat,+common: Nat,+factor: Nat,+unit: Nat,+point: Nat,+even: Bool,+m: Nat,+c: Nat,+mm: Nat,+mp: Nat,
    word: {L.pow2(32n) == base : Nat},fit: N.lt(Nat.add(W.rank(w,base),2n),Add.capacity(base)),
    product: Cell.ProductCell<Product.block(base),W.rank(w,base),d,Nat.mul(coef,n),flag>,
    lower: N.le(Nat.mul(Nat.mul(k,Product.block(base)),d),Nat.mul(coef,n)),safe: N.le(1n+Nat.mul(2n,factor),k),
    scale_pos: N.lt(0n,common),value: {Nat.mul(Nat.mul(coef,n),scale) == Nat.mul(point,common) : Nat},
    stride: {Nat.mul(Nat.mul(Product.block(base),d),scale) == Nat.mul(unit,common) : Nat},
    width: N.lt(1n+Nat.double(m),factor),pos: N.lt(0n,mp),center: {c == Nat.mul(Nat.double(m),mp) : Nat},
    inside: Interval.Resident(even,c,mm,mp,point),nz: {F.F64.is_zero(goal) == False{} : Bool},
    round_lo: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(w,base),unit)) -> {F.under(s,e,w,False{}) == goal : F.F64},
    round_hi: Interval.Resident(even,c,mm,mp,Nat.mul(W.rank(F.W4.add(w,F.W4{0,0,0,2}),base),unit)) ->
      {F.under(s,e,F.W4.add(w,F.W4{0,0,0,2}),False{}) == goal : F.F64}) -> Accept.Accepted<F.Fast.read.round(s,e,F.Cached{w,flag}),goal>:
  Cell.ProductCell{lo,+hi,endpoint} = product
  +r = W.rank(w,base)
  +h = W.rank(F.W4.add(w,F.W4{0,0,0,2}),base)
  +rank = bumped(base,w,word,fit)
  joined(base,s,e,w,flag,goal,factor,unit,point,even,m,c,mm,mp,width,pos,center,inside,nz,round_lo,round_hi,
    Width.room(factor,k,r,safe,Width.coefficient(k,Product.block(base),d,r,Nat.mul(coef,n),lower,hi)),rank,
    enclosed(base,w,h,n,d,coef,point,unit,scale,common,lo,hi,rank,scale_pos,value,stride))
