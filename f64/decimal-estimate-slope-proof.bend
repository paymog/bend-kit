import Base
import ./decimal-estimate-room-proof.bend as Room
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

# Each slope identity is a ground U32 calculation. Transport it to Naturals
# using symbolic powers to avoid unfolding the machine bound (bendlang/bend#1071).
def shifted(+bits: Nat,+word: U32,width: N.lt(bits,32n),same: {U32.shln(1,bits) == word : U32}) ->
    {U32.to_nat(word) == L.pow2(bits) : Nat}:
  %same : {U32.to_nat(_) == L.pow2(bits) : Nat}
  Field.shln_one_nat(bits,width)

def unit() -> {U32.to_nat(262144) == L.pow2(18n) : Nat}:
  shifted(18n,262144,{==},{==})

def weak_low(+word: U32,+mask: U32,+size: Nat,+width: U32,bits: {U32.to_nat(width) == size : Nat},
    mask_eq: {U32.and(word,mask) == word : U32},m: {Bits.mask(width) == mask : U32}) -> N.le(U32.to_nat(word),L.pow2(size)):
  N.le_of_lt(U32.to_nat(word),L.pow2(size),Room.word_low(word,mask,size,width,bits,m,mask_eq))

def mul(+a: U32,+b: U32,+i: Nat,+j: Nat,ar: N.le(U32.to_nat(a),L.pow2(i)),br: N.le(U32.to_nat(b),L.pow2(j)),bounds: N.lt(Nat.add(i,j),32n)) ->
    {U32.to_nat(U32.mul(a,b)) == Nat.mul(U32.to_nat(a),U32.to_nat(b)) : Nat}:
  L.u32_mul_nat(a,b,Room.product_power(U32.to_nat(a),U32.to_nat(b),i,j,32n,L.pow2(32n),{==},ar,br,bounds))

def multiplier() -> N.le(U32.to_nat(78913),L.pow2(17n)):
  weak_low(78913,131071,17n,17,{==},{==},{==})

def short_product(+word: U32,room: N.le(U32.to_nat(word),L.pow2(6n))) ->
    {U32.to_nat(U32.mul(78913,word)) == Nat.mul(U32.to_nat(78913),U32.to_nat(word)) : Nat}:
  mul(78913,word,17n,6n,multiplier(),room,{==})

def unit_fit() -> N.le(U32.to_nat(262144),L.pow2(18n)):
  %Equal.sym(Nat,U32.to_nat(262144),L.pow2(18n),unit()) : N.le(_,L.pow2(18n))
  N.le_refl(L.pow2(18n))

def unit_product(+w: U32,room: N.le(U32.to_nat(w),L.pow2(5n))) ->
    {U32.to_nat(U32.mul(w,262144)) == Nat.mul(U32.to_nat(w),L.pow2(18n)) : Nat}:
  %unit() : {U32.to_nat(U32.mul(w,262144)) == Nat.mul(U32.to_nat(w),_) : Nat}
  mul(w,262144,5n,18n,room,unit_fit(),{==})

def known_multiplier_product(+word: U32,+result: U32,+rank: Nat,
    bits: {U32.mul(78913,word) == result : U32},index: {U32.to_nat(word) == rank : Nat},room: N.le(U32.to_nat(word),L.pow2(6n))) ->
    {U32.to_nat(result) == Nat.mul(U32.to_nat(78913),rank) : Nat}:
  %bits : {U32.to_nat(_) == Nat.mul(U32.to_nat(78913),rank) : Nat}
  %index : {U32.to_nat(U32.mul(78913,word)) == Nat.mul(U32.to_nat(78913),_) : Nat}
  short_product(word,room)

def known_unit_product(+word: U32,+result: U32,+rank: Nat,
    bits: {U32.mul(word,262144) == result : U32},index: {U32.to_nat(word) == rank : Nat},room: N.le(U32.to_nat(word),L.pow2(5n))) ->
    {U32.to_nat(result) == Nat.mul(rank,L.pow2(18n)) : Nat}:
  %bits : {U32.to_nat(_) == Nat.mul(rank,L.pow2(18n)) : Nat}
  %index : {U32.to_nat(U32.mul(word,262144)) == Nat.mul(_,L.pow2(18n)) : Nat}
  unit_product(word,room)

def product53() -> {U32.to_nat(4182389) == Nat.mul(U32.to_nat(78913),53n) : Nat}:
  known_multiplier_product(53,4182389,53n,{==},{==},weak_low(53,63,6n,6,{==},{==},{==}))

def product10() -> {U32.to_nat(789130) == Nat.mul(U32.to_nat(78913),10n) : Nat}:
  known_multiplier_product(10,789130,10n,{==},{==},weak_low(10,63,6n,6,{==},{==},{==}))

def scaled16() -> {U32.to_nat(4194304) == Nat.mul(16n,L.pow2(18n)) : Nat}:
  known_unit_product(16,4194304,16n,{==},{==},weak_low(16,31,5n,5,{==},{==},{==}))

def scaled3() -> {U32.to_nat(786432) == Nat.mul(3n,L.pow2(18n)) : Nat}:
  known_unit_product(3,786432,3n,{==},{==},weak_low(3,31,5n,5,{==},{==},{==}))

def add_difference(+small: U32,+large: U32,+delta: U32,+l: Nat,+h: Nat,
    lo: {U32.to_nat(small) == l : Nat},hi: {U32.to_nat(large) == h : Nat},words: {U32.sub(large,small) == delta : U32},
    order: {U32.is_le(small,large) == True{} : Bool}) -> {Nat.add(l,U32.to_nat(delta)) == h : Nat}:
  +a = U32.to_nat(small)
  +b = U32.to_nat(large)
  +fit : N.le(a,b) = (%L.u32_is_le_nat(small,large) : {_ == True{} : Bool}; order)
  %lo : {Nat.add(_,U32.to_nat(delta)) == h : Nat}
  %hi : {Nat.add(a,U32.to_nat(delta)) == _ : Nat}
  %words : {Nat.add(a,U32.to_nat(_)) == b : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.sub(large,small)),Nat.sub(b,a),L.u32_sub_nat(large,small,fit)) : {Nat.add(a,_) == b : Nat}
  Equal.trans(Nat,Nat.add(a,Nat.sub(b,a)),Nat.add(Nat.sub(b,a),a),b,N.add_comm(a,Nat.sub(b,a)),N.sub_add_cancel(b,a,fit))

def negative() -> {Nat.add(Nat.mul(U32.to_nat(78913),53n),U32.to_nat(11915)) == Nat.mul(16n,L.pow2(18n)) : Nat}:
  add_difference(4182389,4194304,11915,Nat.mul(U32.to_nat(78913),53n),Nat.mul(16n,L.pow2(18n)),product53(),scaled16(),{==},{==})

def positive() -> {Nat.mul(U32.to_nat(78913),10n) == Nat.add(Nat.mul(3n,L.pow2(18n)),U32.to_nat(2698)) : Nat}:
  +m = Nat.mul(U32.to_nat(78913),10n)
  +s = Nat.mul(3n,L.pow2(18n))
  Equal.sym(Nat,Nat.add(s,U32.to_nat(2698)),m,add_difference(786432,789130,2698,s,m,scaled3(),product10(),{==},{==}))
