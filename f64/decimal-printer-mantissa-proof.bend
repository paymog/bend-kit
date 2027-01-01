import Base
import ./f64.bend as F
import ./decimal-estimate-room-proof.bend as Room
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ../bits/bits.bend as Bits
import bend-mathlib@0.8.0.0/nat.bend as N

def low(+x: U32) -> U32: U32.and(x,65535)
def high(+x: U32) -> U32: U32.shrn(x,16n)
def pair(+x: U32,+rest: List<&2,U32>) -> List<&2,U32>: low(x) <> high(x) <> rest
def limbs(+h: U32,+l: U32) -> List<&2,U32>: F.Big.norm(pair(l,pair(h,Nil{})))
def bits_at(+x: U32,+n: U32,+k: Nat,+mask: U32,+base: Nat,+cap: Nat,+half: {L.pow2(k) == base : Nat},word: {L.pow2(32n) == cap : Nat},
    square: {Nat.mul(base,base) == cap : Nat},+nk: {U32.to_nat(n) == k : Nat},+mk: {Bits.mask(n) == mask : U32}) ->
    {Nat.add(Nat.mul(U32.to_nat(U32.shrn(x,k)),base),U32.to_nat(U32.and(x,mask))) == U32.to_nat(x) : Nat} &
    N.lt(U32.to_nat(U32.and(x,mask)),base) & N.lt(U32.to_nat(U32.shrn(x,k)),base):
  +l = U32.to_nat(U32.and(x,mask))
  +h = U32.to_nat(U32.shrn(x,k))
  +v = U32.to_nat(x)
  +reconstruct : {Nat.add(Nat.mul(h,base),l) == v : Nat} = (%half : {Nat.add(Nat.mul(h,_),l) == v : Nat}; Big.mask_split(x,n,k,mask,nk,mk))
  +below : N.lt(l,base) = (%half : N.lt(l,_); Big.low_bound(x,n,k,mask,nk,mk))
  +fit : N.lt(v,cap) = (%word : N.lt(v,_); L.u32_to_nat_lt(x))
  (reconstruct,below,Room.quotient_room(v,h,base,base,cap,l,reconstruct,fit,square))

def bits(+x: U32,+base: Nat,+cap: Nat,half: {L.pow2(16n) == base : Nat},word: {L.pow2(32n) == cap : Nat},square: {Nat.mul(base,base) == cap : Nat}) ->
    {Nat.add(Nat.mul(U32.to_nat(high(x)),base),U32.to_nat(low(x))) == U32.to_nat(x) : Nat} &
    N.lt(U32.to_nat(low(x)),base) & N.lt(U32.to_nat(high(x)),base):
  bits_at(x,16,16n,65535,base,cap,half,word,square,{==},{==})

def fold(+z: Nat,+h: Nat,+l: Nat,+base: Nat,+cap: Nat,+x: Nat,
    square: {Nat.mul(base,base) == cap : Nat},rank: {Nat.add(Nat.mul(h,base),l) == x : Nat}) ->
    {Nat.add(Nat.mul(Nat.add(Nat.mul(z,base),h),base),l) == Nat.add(Nat.mul(z,cap),x) : Nat}:
  +p = Nat.mul(z,base)
  +q = Nat.mul(p,base)
  +r = Nat.mul(h,base)
  %square : {Nat.add(Nat.mul(Nat.add(p,h),base),l) == Nat.add(Nat.mul(z,_),x) : Nat}
  %N.mul_assoc(z,base,base) : {Nat.add(Nat.mul(Nat.add(p,h),base),l) == Nat.add(_,x) : Nat}
  %rank : {Nat.add(Nat.mul(Nat.add(p,h),base),l) == Nat.add(q,_) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(p,h),base),Nat.add(q,r),N.add_mul(p,h,base)) : {Nat.add(_,l) == Nat.add(q,Nat.add(r,l)) : Nat}
  N.add_assoc(q,r,l)

def model(+x: U32,+rest: List<&2,U32>,+base: Nat,+cap: Nat,square: {Nat.mul(base,base) == cap : Nat},
    rank: {Nat.add(Nat.mul(U32.to_nat(high(x)),base),U32.to_nat(low(x))) == U32.to_nat(x) : Nat}) ->
    {Big.value(base,pair(x,rest)) == Nat.add(Nat.mul(Big.value(base,rest),cap),U32.to_nat(x)) : Nat}:
  fold(Big.value(base,rest),U32.to_nat(high(x)),U32.to_nat(low(x)),base,cap,U32.to_nat(x),square,rank)

def finish(+h: U32,+l: U32,+base: Nat,+cap: Nat,+square: {Nat.mul(base,base) == cap : Nat},pos: N.lt(0n,base),
    first: {Nat.add(Nat.mul(U32.to_nat(high(h)),base),U32.to_nat(low(h))) == U32.to_nat(h) : Nat} & N.lt(U32.to_nat(low(h)),base) & N.lt(U32.to_nat(high(h)),base),
    second: {Nat.add(Nat.mul(U32.to_nat(high(l)),base),U32.to_nat(low(l))) == U32.to_nat(l) : Nat} & N.lt(U32.to_nat(low(l)),base) & N.lt(U32.to_nat(high(l)),base)) ->
    {Big.value(base,limbs(h,l)) == Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(l)) : Nat} & Canon.canonical(limbs(h,l),base):
  (he,al,ah) = first
  (le,bl,bh) = second
  +top = pair(h,Nil{})
  +xs = pair(l,top)
  +h0 = U32.to_nat(h)
  +l0 = U32.to_nat(l)
  +a = Big.value(base,top)
  +b = Nat.add(Nat.mul(a,cap),l0)
  +c = Nat.add(Nat.mul(h0,cap),l0)
  +high_rank : {a == h0 : Nat} = Equal.trans(Nat,a,Nat.add(Nat.mul(0n,cap),h0),h0,model(h,Nil{},base,cap,square,he),
    (%Equal.sym(Nat,Nat.mul(0n,cap),0n,N.zero_mul(cap)) : {Nat.add(_,h0) == h0 : Nat}; {==}))
  +full = Equal.trans(Nat,Big.value(base,limbs(h,l)),Big.value(base,xs),c,Big.norm(xs,base),
    Equal.trans(Nat,Big.value(base,xs),b,c,model(l,top,base,cap,square,le),
      Equal.cong(Nat,Nat,v => Nat.add(Nat.mul(v,cap),l0),a,h0,high_rank)))
  (full,Canon.norm(xs,base,pos,(bl,bh,al,ah,Unit{})))

def exact(+h: U32,+l: U32,+base: Nat,+cap: Nat,+half: {L.pow2(16n) == base : Nat},+word: {L.pow2(32n) == cap : Nat},
    +square: {Nat.mul(base,base) == cap : Nat},pos: N.lt(0n,base)) ->
    {Big.value(base,limbs(h,l)) == Nat.add(Nat.mul(U32.to_nat(h),cap),U32.to_nat(l)) : Nat} & Canon.canonical(limbs(h,l),base):
  finish(h,l,base,cap,square,pos,bits(h,base,cap,half,word,square),bits(l,base,cap,half,word,square))
