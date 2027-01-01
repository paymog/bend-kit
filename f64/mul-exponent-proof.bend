import Base
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def word(+a: U32,+b: U32) -> U32: U32.sub(U32.add(a,b),5119)

def literal_le(+a: U32,+b: U32,fit: {U32.is_le(a,b) == True{} : Bool}) -> N.le(U32.to_nat(a),U32.to_nat(b)):
  %L.u32_is_le_nat(a,b) : {_ == True{} : Bool}
  fit

def doubled_room(+n: Nat,+k: Nat,+cap: Nat,+fit: N.lt(n,L.pow2(k)),top: N.lt(L.pow2(1n+k),cap)) -> N.lt(Nat.add(n,n),cap):
  +p = L.pow2(k)
  +sum = Nat.add(p,p)
  +left = N.add_lt_add_right(n,p,n,fit)
  +right = N.add_lt_add_left(n,p,p,fit)
  +fit2 = N.lt_trans(Nat.add(n,n),Nat.add(p,n),sum,left,right)
  N.lt_trans(Nat.add(n,n),L.pow2(1n+k),cap,Cast.lt_right_at(Nat.add(n,n),sum,L.pow2(1n+k),N.double_eq_add_sym(p),fit2),top)

def pow_room(+cap: Nat,is_word: {L.pow2(32n) == cap : Nat}) -> N.lt(Nat.add(U32.to_nat(6142),U32.to_nat(6142)),cap):
  +lt : N.lt(U32.to_nat(6142),U32.to_nat(8192)) = (%L.u32_is_lt_nat(6142,8192) : {_ == True{} : Bool}; {==})
  +bound : {U32.to_nat(8192) == L.pow2(13n) : Nat} = (%Equal.sym(U32,8192,U32.shln(1,13n),{==}) : {U32.to_nat(_) == L.pow2(13n) : Nat}; Field.shln_one_nat(13n,{==}))
  doubled_room(U32.to_nat(6142),13n,cap,Cast.lt_right_at(U32.to_nat(6142),U32.to_nat(8192),L.pow2(13n),bound,lt),
    Cast.lt_right_at(L.pow2(14n),L.pow2(32n),cap,is_word,Field.pow2_lt(14n,32n,{==})))

def sum_lower(+x: Nat,+y: Nat,a: N.le(U32.to_nat(4097),x),b: N.le(U32.to_nat(4097),y)) -> N.le(U32.to_nat(5119),Nat.add(x,y)):
  +lo = U32.to_nat(4097)
  +mid = Nat.add(lo,lo)
  +next = Nat.add(x,lo)
  +out = Nat.add(x,y)
  +small : N.le(U32.to_nat(5119),mid) = literal_le(5119,8194,{==})
  N.le_trans(U32.to_nat(5119),mid,out,small,N.le_trans(mid,next,out,N.add_le_add_right(lo,x,lo,a),N.add_le_add_left(lo,y,x,b)))

def sum_upper(+x: Nat,+y: Nat,a: N.le(x,U32.to_nat(6142)),b: N.le(y,U32.to_nat(6142))) -> N.le(Nat.add(x,y),Nat.add(U32.to_nat(6142),U32.to_nat(6142))):
  +hi = U32.to_nat(6142)
  +mid = Nat.add(x,hi)
  +out = Nat.add(hi,hi)
  N.le_trans(Nat.add(x,y),mid,out,N.add_le_add_left(y,hi,x,b),N.add_le_add_right(x,hi,hi,a))

def exact(+cap: Nat,+a: U32,+b: U32,+is_word: {L.pow2(32n) == cap : Nat},
    low_a: N.le(U32.to_nat(4097),U32.to_nat(a)),high_a: N.le(U32.to_nat(a),U32.to_nat(6142)),
    low_b: N.le(U32.to_nat(4097),U32.to_nat(b)),high_b: N.le(U32.to_nat(b),U32.to_nat(6142))) ->
    {Nat.add(U32.to_nat(word(a,b)),U32.to_nat(5119)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +sum = Nat.add(x,y)
  +limit = Nat.add(U32.to_nat(6142),U32.to_nat(6142))
  +in_word = N.lt_of_le_of_lt(sum,limit,cap,sum_upper(x,y,high_a,high_b),pow_room(cap,is_word))
  +u = U32.add(a,b)
  +value = U32.to_nat(u)
  +offset = U32.to_nat(5119)
  +rank = L.u32_add_nat(a,b,Big.below_word(sum,cap,is_word,in_word))
  +low = Cell.le_right_at(offset,sum,value,Equal.sym(Nat,value,sum,rank),sum_lower(x,y,low_a,low_b))
  +native = word(a,b)
  +raw = U32.sub(u,5119)
  +v = Nat.add(U32.to_nat(raw),offset)
  +cast = Equal.cong(U32,Nat,k => Nat.add(U32.to_nat(k),offset),native,raw,{==})
  Equal.trans(Nat,Nat.add(U32.to_nat(native),offset),v,sum,cast,
    Equal.trans(Nat,v,value,sum,Offset.difference(u,5119,low),rank))
