import Base
import ./decimal-estimate-word-proof.bend as W
import ./decimal-limb-proof.bend as Big
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def prod_cap(+a: Nat,+b: Nat,+p: Nat,+q: Nat,+cap: Nat,al: N.le(a,p),bl: N.le(b,q),fit: N.lt(Nat.mul(p,q),cap)) ->
    N.lt(Nat.mul(a,b),cap):
  +mid = Nat.mul(p,b)
  +end = Nat.mul(p,q)
  N.lt_of_le_of_lt(Nat.mul(a,b),end,cap,N.le_trans(Nat.mul(a,b),mid,end,
    N.mul_le_mul_right(a,p,b,al),N.mul_le_mul_left(b,q,p,bl)),fit)

# Keep large ranks symbolic while moving bounds (bendlang/bend#1071).
def rank_lt(+x: Nat,+y: Nat,+cap: Nat,eq: {x == y : Nat},room: N.lt(x,cap)) -> N.lt(y,cap):
  %eq : N.lt(_,cap)
  room

def product_power(+a: Nat,+b: Nat,+i: Nat,+j: Nat,+k: Nat,+cap: Nat,
    cut: {L.pow2(k) == cap : Nat},al: N.le(a,L.pow2(i)),bl: N.le(b,L.pow2(j)),fit: N.lt(Nat.add(i,j),k)) ->
    N.lt(Nat.mul(a,b),cap):
  +out = Nat.mul(L.pow2(i),L.pow2(j))
  prod_cap(a,b,L.pow2(i),L.pow2(j),cap,al,bl,
    (%cut : N.lt(out,_); rank_lt(L.pow2(Nat.add(i,j)),out,L.pow2(k),Field.pow2_add(i,j),Field.pow2_lt(Nat.add(i,j),k,fit))))

def word_low(+w: U32,+m: U32,+k: Nat,+width: U32,bits: {U32.to_nat(width) == k : Nat},mask: {Bits.mask(width) == m : U32},
    same: {U32.and(w,m) == w : U32}) -> N.lt(U32.to_nat(w),L.pow2(k)):
  %same : N.lt(U32.to_nat(_),L.pow2(k))
  Big.low_bound(w,width,k,m,bits,mask)

def source_max(+x: U32,bound: N.le(U32.to_nat(x),2099n)) -> N.le(Nat.add(U32.to_nat(x),24n),L.pow2(12n)):
  N.le_trans(Nat.add(U32.to_nat(x),24n),2123n,L.pow2(12n),N.add_le_add_right(U32.to_nat(x),2099n,24n,bound),{==})

def quotient_room(+value: Nat,+q: Nat,+u: Nat,+block: Nat,+cap: Nat,+r: Nat,
    total: {Nat.add(Nat.mul(q,u),r) == value : Nat},room: N.lt(value,cap),split: {Nat.mul(block,u) == cap : Nat}) -> N.lt(q,block):
  +prod = Nat.mul(q,u)
  +min : N.le(prod,value) = (%total : N.le(prod,_); N.le_add_right(prod,r))
  N.lt_of_mul_lt_mul_right(q,block,u,(%Equal.sym(Nat,Nat.mul(block,u),cap,split) : N.lt(prod,_); N.lt_of_le_of_lt(prod,value,cap,min,room)))

def index_room(+p: U32,+u: Nat,+block: Nat,+cap: Nat,unit: {L.pow2(18n) == u : Nat},+word: {L.pow2(32n) == cap : Nat},
    split: {Nat.mul(block,u) == cap : Nat},room: N.lt(Nat.add(block,70n),cap)) -> N.lt(Nat.add(U32.to_nat(U32.shrn(p,18n)),70n),cap):
  +q = U32.to_nat(U32.shrn(p,18n))
  +r = U32.to_nat(U32.and(p,262143))
  +value = U32.to_nat(p)
  +fits : N.lt(value,cap) = (%word : N.lt(value,_); L.u32_to_nat_lt(p))
  +low = quotient_room(value,q,u,block,cap,r,W.division(p,u,value,unit,{==}),fits,split)
  N.lt_trans(Nat.add(q,70n),Nat.add(block,70n),cap,N.add_lt_add_right(q,block,70n,low),room)

def finish(+x: U32,+m: U32,+u: Nat,+q: Nat,+cap: Nat,+block: {L.pow2(18n) == u : Nat},+word: {L.pow2(32n) == cap : Nat},
    split: {Nat.mul(q,u) == cap : Nat},index: N.lt(Nat.add(q,70n),cap),
    +input: N.le(Nat.add(U32.to_nat(x),24n),L.pow2(12n)),m_fit: N.le(U32.to_nat(m),L.pow2(17n))) -> W.Estimate<m,x,u>:
  +a = Nat.add(U32.to_nat(x),24n)
  +p = L.pow2(12n)
  +sum : N.lt(p,cap) = (%word : N.lt(p,_); Field.pow2_lt(12n,32n,{==}))
  W.words(m,x,u,cap,block,word,N.lt_of_le_of_lt(a,p,cap,input,sum),
    product_power(a,U32.to_nat(m),12n,17n,32n,cap,word,input,m_fit,{==}),index_room(W.product(m,x),u,q,cap,block,word,split,index))

def index_cap(+q: Nat,+next: Nat,+cap: Nat,double: {Nat.double(q) == next : Nat},small: N.lt(70n,q),bound: N.lt(next,cap)) ->
    N.lt(Nat.add(q,70n),cap):
  +sum = Nat.add(q,q)
  +eq = Equal.trans(Nat,next,Nat.double(q),sum,Equal.sym(Nat,Nat.double(q),next,double),N.double_eq_add(q))
  N.lt_trans(Nat.add(q,70n),sum,cap,N.add_lt_add_left(70n,q,q,small),
    (%eq : N.lt(_,cap); bound))

# Transport the exponent rather than comparing the expanded powers.
def split_power(+i: Nat,+j: Nat,+k: Nat,eq: {Nat.add(i,j) == k : Nat}) ->
    {Nat.mul(L.pow2(i),L.pow2(j)) == L.pow2(k) : Nat}:
  Equal.trans(Nat,Nat.mul(L.pow2(i),L.pow2(j)),L.pow2(Nat.add(i,j)),L.pow2(k),
    Equal.sym(Nat,L.pow2(Nat.add(i,j)),Nat.mul(L.pow2(i),L.pow2(j)),Field.pow2_add(i,j)),
    Equal.cong(Nat,Nat,L.pow2,Nat.add(i,j),k,eq))

def index_power(+i: Nat,+k: Nat,small: N.lt(70n,L.pow2(i)),fit: N.lt(1n+i,k)) ->
    N.lt(Nat.add(L.pow2(i),70n),L.pow2(k)):
  index_cap(L.pow2(i),L.pow2(1n+i),L.pow2(k),{==},small,Field.pow2_lt(1n+i,k,fit))

def shipped(+x: U32,bound: N.le(U32.to_nat(x),2099n)) -> W.Estimate<78913,x,L.pow2(18n)>:
  +u = L.pow2(18n)
  +q = L.pow2(14n)
  +cap = L.pow2(32n)
  finish(x,78913,u,q,cap,{==},{==},split_power(14n,18n,32n,{==}),
    index_power(14n,32n,{==},{==}),source_max(x,bound),
    N.le_of_lt(U32.to_nat(78913),L.pow2(17n),word_low(78913,131071,17n,17,{==},{==},{==})))
