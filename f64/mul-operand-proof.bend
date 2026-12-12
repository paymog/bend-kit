import Base
import ./f64.bend as F
import ./mul-unpack-proof.bend as Parts
import ./decimal-nearest-proof.bend as W
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-limb-proof.bend as Big
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def nat_nz(n: Nat,p: N.lt(0n,n)) -> {Nat.is_eq(n,0n) == False{} : Bool}:
  match n:
    case 0n: Empty.absurd({True{} == False{} : Bool},N.lt_irrefl(0n)(p))
    case 1n+k: {==}

def word_nz(+a: U32,p: N.lt(0n,U32.to_nat(a))) -> {U32.is_zero(a) == False{} : Bool}:
  Equal.trans(Bool,U32.is_zero(a),Nat.is_eq(U32.to_nat(a),0n),False{},L.u32_is_eq_nat(a,0),nat_nz(U32.to_nat(a),p))

def sig_nz(+h: U32,bounds: N.le(L.pow2(20n),U32.to_nat(U.sig_word(h))) & N.lt(U32.to_nat(U.sig_word(h)),L.pow2(21n))) ->
    {U32.is_zero(U.sig_word(h)) == False{} : Bool}:
  (lo,_) = bounds
  word_nz(U.sig_word(h),N.lt_of_lt_of_le(0n,L.pow2(20n),U32.to_nat(U.sig_word(h)),Field.pow2_pos(20n),lo))

def zero_at(z: Bool,+h: U32,+l: U32,flag: {U32.is_zero(Fields.exponent(h)) == z : Bool},
    rank: {Fields.high(h) == Bool.pick(U32,z,Sig.fraction(h),U.sig_word(h)) : U32}) ->
    {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool,U32.is_zero(Fields.exponent(h)),True{},flag) : {Bool.not(Bool.and(U32.is_zero(Fields.high(h)),U32.is_zero(l))) == Bool.not(Bool.and(_,Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)))) : Bool}
      Equal.cong(U32,Bool,w => Bool.not(Bool.and(U32.is_zero(w),U32.is_zero(l))),Fields.high(h),Sig.fraction(h),rank)
    case False{}:
      %Equal.sym(Bool,U32.is_zero(Fields.exponent(h)),False{},flag) : {Bool.not(Bool.and(U32.is_zero(Fields.high(h)),U32.is_zero(l))) == Bool.not(Bool.and(_,Bool.and(U32.is_zero(Sig.fraction(h)),U32.is_zero(l)))) : Bool}
      %Equal.sym(U32,Fields.high(h),U.sig_word(h),rank) : {Bool.not(Bool.and(U32.is_zero(_),U32.is_zero(l))) == True{} : Bool}
      %Equal.sym(Bool,U32.is_zero(U.sig_word(h)),False{},sig_nz(h,Sig.sig_range(h))) : {Bool.not(Bool.and(_,U32.is_zero(l))) == True{} : Bool}
      {==}

def first_binade(z: Bool,+e: U32,+out: U32,small: {U32.is_lt(e,1) == z : Bool},
    pick: {out == Bool.pick(U32,z,1,e) : U32}) -> N.le(1n,U32.to_nat(out)):
  match z:
    case True{}:
      %Equal.sym(U32,out,1,pick) : N.le(1n,U32.to_nat(_))
      {==}
    case False{}:
      %Equal.sym(U32,out,e,pick) : N.le(1n,U32.to_nat(_))
      N.le_of_not_lt(U32.to_nat(e),1n,(%L.u32_is_lt_nat(e,1) : {_ == False{} : Bool}; small))

def sig_bound(+cap: Nat,+h: U32,+l: U32,+b: Nat,+r: Nat,word: {L.pow2(32n) == cap : Nat},
    high: N.lt(U32.to_nat(Fields.high(h)),b),span: {Nat.mul(b,cap) == r : Nat}) -> N.lt(W.rank(cap,Parts.mantissa(h,l)),r):
  Packed.rank_room(U32.to_nat(Fields.high(h)),U32.to_nat(l),cap,b,r,
    Cast.lt_right_at(U32.to_nat(l),L.pow2(32n),cap,word,L.u32_to_nat_lt(l)),high,span)

type Finite<-cap: Nat,-h: U32,-l: U32> is Data:
  Finite{zero: {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool},
    rank: N.lt(W.rank(cap,Parts.mantissa(h,l)),L.pow2(53n)),
    exponent: {U32.to_nat(Parts.exponent(h)) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    lower: N.le(U32.to_nat(4097),U32.to_nat(Parts.exponent(h))),upper: N.le(U32.to_nat(Parts.exponent(h)),U32.to_nat(6142))}

def ranges(+cap: Nat,+h: U32,+l: U32,+be: Nat,+bias: Nat,+word: {L.pow2(32n) == cap : Nat},
    +rank: {U32.to_nat(Fields.biased(h)) == be : Nat},+bias_rank: {U32.to_nat(4096) == bias : Nat},
    +low: N.le(1n,be),+high: N.le(be,2046n),size: N.lt(Nat.add(2046n,bias),cap),
    low_eq: {Nat.add(1n,bias) == U32.to_nat(4097) : Nat},high_eq: {Nat.add(2046n,bias) == U32.to_nat(6142) : Nat},
    hal: {Nat.mul(L.pow2(21n),cap) == L.pow2(53n) : Nat},hi_fit: N.lt(U32.to_nat(Fields.high(h)),L.pow2(21n)),
    zero: {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}) -> Finite<cap,h,l>:
  +x = Fields.biased(h)
  +s = Nat.add(be,bias)
  +e = U32.to_nat(Parts.exponent(h))
  +sl = Nat.add(1n,bias)
  +sh = Nat.add(2046n,bias)
  +room = N.lt_of_le_of_lt(s,sh,cap,N.add_le_add_right(be,2046n,bias,high),size)
  +sum = Equal.cong(Nat,Nat,t => Nat.add(t,U32.to_nat(4096)),U32.to_nat(x),be,rank)
  +base = Equal.cong(Nat,Nat,t => Nat.add(be,t),U32.to_nat(4096),bias,bias_rank)
  +at_nat = Equal.trans(Nat,Nat.add(U32.to_nat(x),U32.to_nat(4096)),Nat.add(be,U32.to_nat(4096)),s,sum,base)
  +value = L.u32_add_nat(x,4096,Big.below_word(Nat.add(U32.to_nat(x),U32.to_nat(4096)),cap,word,
    (%Equal.sym(Nat,Nat.add(U32.to_nat(x),U32.to_nat(4096)),s,at_nat) : N.lt(_,cap); room)))
  +exact = Equal.trans(Nat,e,Nat.add(U32.to_nat(x),U32.to_nat(4096)),s,value,at_nat)
  Finite{zero,sig_bound(cap,h,l,L.pow2(21n),L.pow2(53n),word,hi_fit,hal),value,
    Cell.le_left_at(U32.to_nat(4097),sl,e,Equal.sym(Nat,sl,U32.to_nat(4097),low_eq),
      Cell.le_right_at(sl,s,e,Equal.sym(Nat,e,s,exact),N.add_le_add_right(1n,be,bias,low))),
    Cell.le_right_at(e,sh,U32.to_nat(6142),high_eq,Cell.le_left_at(e,s,sh,exact,N.add_le_add_right(be,2046n,bias,high)))}

def bound_sum(+cap: Nat,word: {L.pow2(32n) == cap : Nat}) -> N.lt(Nat.add(2046n,U32.to_nat(4096)),cap):
  +m = Nat.add(2046n,U32.to_nat(4096))
  +limit = U32.to_nat(8192)
  +rank : {limit == L.pow2(13n) : Nat} = (%Equal.sym(U32,8192,U32.shln(1,13n),{==}) : {U32.to_nat(_) == L.pow2(13n) : Nat}; Field.shln_one_nat(13n,{==}))
  +le : N.le(m,U32.to_nat(6142)) = {==}
  +lt : N.lt(U32.to_nat(6142),limit) = (%L.u32_is_lt_nat(6142,8192) : {_ == True{} : Bool}; {==})
  +room = Cast.lt_right_at(L.pow2(13n),L.pow2(32n),cap,word,Field.pow2_lt(13n,32n,{==}))
  N.lt_trans(m,limit,cap,N.lt_of_le_of_lt(m,U32.to_nat(6142),limit,le,lt),(%Equal.sym(Nat,limit,L.pow2(13n),rank) : N.lt(_,cap); room))

def from_fields(+cap: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == cap : Nat},
    hal: {Nat.mul(L.pow2(21n),cap) == L.pow2(53n) : Nat},fields: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) -> Finite<cap,h,l>:
  Fields.FieldProof{high,upper,select} = fields
  +e = Fields.exponent(h)
  +be = Fields.biased(h)
  +low = first_binade(U32.is_lt(e,1),e,be,{==},Offset.max_pick(e,1))
  ranges(cap,h,l,U32.to_nat(be),U32.to_nat(4096),word,{==},{==},low,upper,bound_sum(cap,word),{==},{==},hal,high,
    zero_at(U32.is_lt(e,1),h,l,Parts.tiny(e),select))

def exact(+cap: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == cap : Nat},fin: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool}) -> Finite<cap,h,l>:
  +a = L.pow2(21n)
  +b = L.pow2(32n)
  +c = L.pow2(53n)
  +hal = Equal.trans(Nat,Nat.mul(a,cap),Nat.mul(a,b),c,
    Equal.cong(Nat,Nat,t => Nat.mul(a,t),cap,b,Equal.sym(Nat,b,cap,word)),Pow.split_power(21n,32n,53n,{==}))
  from_fields(cap,h,l,word,hal,Fields.exact(h,fin))
