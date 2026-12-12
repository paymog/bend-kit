import Base
import ./f64.bend as F
import ./powers.bend as P
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-shift-word-proof.bend as Shift
import ./decimal-nearest-proof.bend as W
import ./decimal-add-proof.bend as Add
import ./decimal-large-shift-proof.bend as Large
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower(+f: F.W2,+near: Bool) -> F.W2:
  F.W2.sub(F.W2.shl(f,2),F.W2{0,Bool.pick(U32,near,1,2)})

def upper(+f: F.W2) -> F.W2: F.W2.inc(F.W2.inc(F.W2.shl(f,2)))

def center(+f: F.W2) -> F.W2: F.W2.shl(f,2)

def bind_floors(+near: Bool,+even: Bool,+index: U32,lo: Maybe<&2,F.Floor>,hi: Maybe<&2,F.Floor>,mid: Maybe<&2,F.Floor>) -> Maybe<&2,String>:
  do Maybe<&2,String>:
    lower : F.Floor <- lo
    upper : F.Floor <- hi
    center : F.Floor <- mid
    return F.Fast.show.floors(near,even,index,lower,upper,center)

def setup(+near: Bool,+even: Bool,+index: U32,+f: F.W2,+p: P.Power,+s: U32) -> Maybe<&2,String>:
  bind_floors(near,even,index,F.Fast.floor(s,F.Fast.mul(lower(f,near),p)),F.Fast.floor(s,F.Fast.mul(upper(f),p)),
    F.Fast.floor(U32.sub(s,1),F.Fast.mul(center(f),p)))

def exp(p: P.Power) -> U32:
  match p:
    case P.Power{_,_,_,_,e,_}: e

def native_spelling(+near: Bool,+even: Bool,+index: U32,+f: F.W2,p: P.Power,+be: U32) ->
    {F.Fast.show.power(f,be,near,even,index,p) == setup(near,even,index,f,p,Shift.amount(be,exp(p))) : Maybe<&2,String>}:
  match p:
    case P.Power{+a,+b,+c,+d,+e,+k}: {==}

def numer(+cap: Nat,+w: F.W2,+n: Nat) -> Nat: Nat.mul(W.rank(cap,w),n)

def denom(+cap: Nat,+s: U32,+d: Nat) -> Nat: Nat.mul(L.pow2(U32.to_nat(s)),Nat.mul(Product.block(cap),d))

def accepted(+half: Nat,+cap: Nat,+x: F.W2,+p: P.Power,+s: U32,+d: Nat,+n: Nat,+radix: Add.Radix<half,cap>,
    +word: {L.pow2(32n) == cap : Nat},+cap_pos: N.lt(0n,cap),+d_pos: N.lt(0n,d),x_pos: N.lt(0n,W.rank(cap,x)),
    cell: Cell.TableCell<Product.power_rank(cap,p),d,n,Product.power_exact(p)>) ->
    Floor.RationalFloor<cap,denom(cap,s,d),numer(cap,x,n),F.Fast.floor(s,F.Fast.mul(x,p))>:
  +block = Product.block(cap)
  +bpos = Large.product_positive(cap,cap,cap_pos,cap_pos)
  Floor.native(cap,s,F.Fast.mul(x,p),d,numer(cap,x,n),word,cap_pos,Large.product_positive(block,d,bpos,d_pos),
    Product.native(half,cap,x,p,d,n,radix,cap_pos,x_pos,d_pos,cell))

def accept_three(+half: Nat,+cap: Nat,+near: Bool,+f: F.W2,+p: P.Power,+s: U32,+d: Nat,+n: Nat,+radix: Add.Radix<half,cap>,
    +word: {L.pow2(32n) == cap : Nat},+cap_pos: N.lt(0n,cap),+d_pos: N.lt(0n,d),
    l: N.lt(0n,W.rank(cap,lower(f,near))),h: N.lt(0n,W.rank(cap,upper(f))),c: N.lt(0n,W.rank(cap,center(f))),
    cells: Cell.TableCell<Product.power_rank(cap,p),d,n,Product.power_exact(p)> &
      Cell.TableCell<Product.power_rank(cap,p),d,n,Product.power_exact(p)> &
      Cell.TableCell<Product.power_rank(cap,p),d,n,Product.power_exact(p)>) ->
    Floor.RationalFloor<cap,denom(cap,s,d),numer(cap,lower(f,near),n),F.Fast.floor(s,F.Fast.mul(lower(f,near),p))> &
    Floor.RationalFloor<cap,denom(cap,s,d),numer(cap,upper(f),n),F.Fast.floor(s,F.Fast.mul(upper(f),p))> &
    Floor.RationalFloor<cap,denom(cap,U32.sub(s,1),d),numer(cap,center(f),n),F.Fast.floor(U32.sub(s,1),F.Fast.mul(center(f),p))>:
  (first,last,middle) = cells
  (accepted(half,cap,lower(f,near),p,s,d,n,radix,word,cap_pos,d_pos,l,first),
   accepted(half,cap,upper(f),p,s,d,n,radix,word,cap_pos,d_pos,h,last),
   accepted(half,cap,center(f),p,U32.sub(s,1),d,n,radix,word,cap_pos,d_pos,c,middle))
