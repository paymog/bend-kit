import Base
import ./f64.bend as F
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-clamp-proof.bend as Clamp
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-cache-product-proof.bend as Product
import ./decimal-estimate-room-proof.bend as Powers
import ./decimal-nearest-proof.bend as W
import ./round-clz-proof.bend as Clz
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power_product(+a: Nat,+b: Nat,+n: Nat,+d: Nat,rank: {Nat.add(a,b) == n : Nat}) ->
    {Nat.mul(L.pow2(a),Nat.mul(L.pow2(b),d)) == Nat.mul(L.pow2(n),d) : Nat}:
  +x = L.pow2(a)
  +y = L.pow2(b)
  Equal.trans(Nat,Nat.mul(x,Nat.mul(y,d)),Nat.mul(Nat.mul(x,y),d),Nat.mul(L.pow2(n),d),
    Equal.sym(Nat,Nat.mul(Nat.mul(x,y),d),Nat.mul(x,Nat.mul(y,d)),N.mul_assoc(x,y,d)),
    Equal.cong(Nat,Nat,j => Nat.mul(j,d),Nat.mul(x,y),L.pow2(n),Powers.split_power(a,b,n,rank)))

def quotient(+q: Nat,+n: Nat,+d: Nat,+limit: Nat,lower: N.le(Nat.mul(q,d),n),upper: N.lt(n,Nat.mul(limit,d))) -> N.lt(q,limit):
  N.lt_of_mul_lt_mul_right(q,limit,d,N.lt_of_le_of_lt(Nat.mul(q,d),n,Nat.mul(limit,d),lower,upper))

def upper(+m: Nat,+p: Nat,+d: Nat,+width: Nat,+cache: Nat,+shift: Nat,+limit: Nat,+s: Nat,+t: Nat,
    left: {Nat.add(width,cache) == s : Nat},right: {Nat.add(limit,shift) == t : Nat},fit: N.le(s,t),
    m_fit: N.le(m,L.pow2(width)),p_fit: N.lt(p,Nat.mul(L.pow2(cache),d))) ->
    N.lt(Nat.mul(m,p),Nat.mul(L.pow2(limit),Nat.mul(L.pow2(shift),d))):
  +w = L.pow2(width)
  +c = L.pow2(cache)
  +k = L.pow2(limit)
  +y = L.pow2(shift)
  +base = Nat.mul(c,d)
  +a = Nat.mul(m,p)
  +b = Nat.mul(w,p)
  +v = Nat.mul(w,base)
  +r = Nat.mul(k,Nat.mul(y,d))
  +u = Nat.mul(L.pow2(s),d)
  +z = Nat.mul(L.pow2(t),d)
  +first = N.lt_of_le_of_lt(a,b,v,N.mul_le_mul_right(m,w,p,m_fit),Cell.times_right_lt(p,base,w,Field.pow2_pos(width),p_fit))
  +next = Cell.le_right_at(u,z,r,Equal.sym(Nat,r,z,power_product(limit,shift,t,d,right)),N.mul_le_mul_right(L.pow2(s),L.pow2(t),d,Clz.pow_le(s,t,fit)))
  N.lt_of_lt_of_le(a,u,r,Floor.lt_right_at(a,v,u,power_product(width,cache,s,d,left),first),next)

def high_word(+cap: Nat,+hal: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},
    r: N.lt(W.rank(cap,F.W2{h,l}),Nat.mul(hal,cap)),pos: N.lt(0n,hal)) -> Clamp.HighRoom(cap,F.W2{h,l}):
  +u = U32.to_nat(h)
  +v = U32.to_nat(l)
  +m = Nat.mul(u,cap)
  +lim = Nat.mul(hal,cap)
  +n = W.rank(cap,F.W2{h,l})
  +high = N.lt_of_mul_lt_mul_right(u,hal,cap,N.lt_of_le_of_lt(m,n,lim,N.le_add_right(m,v),r))
  +half_lt = Floor.lt_right_at(hal,Nat.add(hal,hal),cap,double,
    D.lt_at(hal,Nat.add(hal,0n),Nat.add(hal,hal),N.add_zero_sym(hal),N.add_lt_add_left(0n,hal,hal,pos)))
  N.lt_of_le_of_lt(1n+u,hal,cap,N.succ_le_of_lt(u,hal,high),half_lt)

def room(+cap: Nat,+hal: Nat,w: F.W2,word: {L.pow2(32n) == cap : Nat},double: {Nat.add(hal,hal) == cap : Nat},
    r: N.lt(W.rank(cap,w),Nat.mul(hal,cap)),pos: N.lt(0n,hal)) -> Clamp.HighRoom(cap,w):
  match w:
    case F.W2{h,l}: high_word(cap,hal,h,l,word,double,r,pos)
