import Base
import ./f64.bend as F
import ./decimal-small-shift-proof.bend as Small
import ./decimal-whole-shift-proof.bend as Whole
import ./decimal-quotient-word-proof.bend as W
import ./decimal-sub-proof.bend as Sub
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room_at(+a: U32,+j: Nat,fit: N.lt(U32.to_nat(a),L.pow2(j))) -> {Field.high(32n,j,Field.word(a)) == 0n : Nat}:
  +n = U32.to_nat(a)
  +p = L.pow2(j)
  +div = Nat.div(n,p)
  +rank : {Nat.add(Nat.mul(0n,p),n) == n : Nat} =
    (%Equal.sym(Nat,Nat.mul(0n,p),0n,N.zero_mul(p)) : {Nat.add(_,n) == n : Nat}; {==})
  %Equal.sym(Nat,Field.high(32n,j,Field.word(a)),Nat.div(Word.to_nat(32n,Field.word(a)),p),Field.high_div(32n,j,Field.word(a))) : {_ == 0n : Nat}
  %Equal.sym(Nat,Word.to_nat(32n,Field.word(a)),n,Field.word_nat(a)) : {Nat.div(_,p) == 0n : Nat}
  Equal.sym(Nat,0n,div,L.div_unique(p,0n,n,n,Field.pow2_pos(j),fit,rank))

def zero_word(+k: U32,test: {U32.is_zero(k) == True{} : Bool}) -> {k == 0 : U32}:
  L.u32_to_nat_inj(k,0,N.eq_of_is_eq(U32.to_nat(k),0n,(%L.u32_is_eq_nat(k,0) : {_ == True{} : Bool}; test)))

def bit_case(z: Bool,+k: U32,+base: Nat,+a: U32,+b: U32,+c: U32,+d: U32,fit: N.lt(U32.to_nat(k),32n),
    test: {U32.is_zero(k) == z : Bool},word: {L.pow2(32n) == base : Nat},room: {Field.high(32n,U32.to_nat(U32.sub(32,k)),Field.word(a)) == 0n : Nat}) ->
    {W.rank(F.W4.shl(F.W4{a,b,c,d},k),base) == Nat.mul(W.rank(F.W4{a,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  match z:
    case False{}: Small.nonzero_left(k,base,a,b,c,d,fit,test,word,room)
    case True{}:
      +w : F.W4 = F.W4{a,b,c,d}
      +v = W.rank(w,base)
      %Equal.sym(U32,k,0,zero_word(k,test)) : {W.rank(F.W4.shl(w,_),base) == Nat.mul(v,L.pow2(U32.to_nat(_))) : Nat}
      Equal.sym(Nat,Nat.mul(v,1n),v,N.mul_one(v))

def masked(+k: U32,+q: Nat,+r: Nat,fit: N.lt(r,32n),sum: {Nat.add(Nat.mul(q,32n),r) == U32.to_nat(k) : Nat}) ->
    {U32.to_nat(U32.and(k,31)) == r : Nat}:
  +m = Nat.mod(U32.to_nat(k),32n)
  Equal.trans(Nat,U32.to_nat(U32.and(k,31)),m,r,Field.mask_mod(k,5,{==}),Equal.sym(Nat,r,m,L.mod_unique(q,r,U32.to_nat(k),32n,fit,sum)))

def limbs(+k: U32,+q: Nat,+r: Nat,fit: N.lt(r,32n),sum: {Nat.add(Nat.mul(q,32n),r) == U32.to_nat(k) : Nat}) ->
    {U32.to_nat(U32.shrn(k,5n)) == q : Nat}:
  +m = Nat.div(U32.to_nat(k),32n)
  Equal.trans(Nat,U32.to_nat(U32.shrn(k,5n)),m,q,Field.shrn_nat(k,5n),Equal.sym(Nat,q,m,L.div_unique(32n,q,r,U32.to_nat(k),{==},fit,sum)))

def one_limb(+k: U32,+w: F.W4,+r: Nat,fit: N.lt(r,32n),sum: {Nat.add(Nat.mul(1n,32n),r) == U32.to_nat(k) : Nat},small: N.lt(U32.to_nat(k),128n)) ->
    {F.W4.shl(w,k) == F.W4.shl.bits(U32.and(k,31),F.W4.slide1(w)) : F.W4}:
  +wide = Small.word_not_ge(k,128,Small.word_lt(k,128,128n,{==},small))
  %Equal.sym(Bool,U32.is_ge(k,128),False{},wide) : {F.W4.shl.wide(_,k,w) == F.W4.shl.bits(U32.and(k,31),F.W4.slide1(w)) : F.W4}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(k,5n)),1n,limbs(k,1n,r,fit,sum)) :
    {F.W4.shl.limbs(_,U32.and(k,31),w) == F.W4.shl.bits(U32.and(k,31),F.W4.slide1(w)) : F.W4}
  {==}

def factor_at(+h: Nat,+r: Nat,+n: Nat,+base: Nat,width: {L.pow2(h) == base : Nat},sum: {Nat.add(h,r) == n : Nat}) ->
    {L.pow2(n) == Nat.mul(base,L.pow2(r)) : Nat}:
  %sum : {L.pow2(_) == Nat.mul(base,L.pow2(r)) : Nat}
  %width : {L.pow2(Nat.add(h,r)) == Nat.mul(_,L.pow2(r)) : Nat}
  Field.pow2_add(h,r)

def across(+k: U32,+base: Nat,+b: U32,+c: U32,+d: U32,+r: Nat,+word: {L.pow2(32n) == base : Nat},
    +fit: N.lt(r,32n),+sum: {Nat.add(32n,r) == U32.to_nat(k) : Nat},small: N.lt(U32.to_nat(k),128n),
    room: {Field.high(32n,U32.to_nat(U32.sub(32,U32.and(k,31))),Field.word(b)) == 0n : Nat}) ->
    {W.rank(F.W4.shl(F.W4{0,b,c,d},k),base) == Nat.mul(W.rank(F.W4{0,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  +w : F.W4 = F.W4{0,b,c,d}
  +j = U32.and(k,31)
  +v = W.rank(w,base)
  +mid = W.rank(F.W4.slide1(w),base)
  +count : {U32.to_nat(j) == r : Nat} = masked(k,1n,r,fit,sum)
  +p = L.pow2(U32.to_nat(j))
  +s = L.pow2(U32.to_nat(k))
  +q = L.pow2(r)
  +out = F.W4.shl.bits(j,F.W4.slide1(w))
  +j_fit : N.lt(U32.to_nat(j),32n) = (%Equal.sym(Nat,U32.to_nat(j),r,count) : N.lt(_,32n); fit)
  +shift : {W.rank(out,base) == Nat.mul(mid,p) : Nat} =
    (%Small.small_left(j,F.W4.slide1(w),j_fit) : {W.rank(_,base) == Nat.mul(mid,p) : Nat}
     bit_case(U32.is_zero(j),j,base,b,c,d,0,j_fit,{==},word,room))
  %Equal.sym(F.W4,F.W4.shl(w,k),out,one_limb(k,w,r,fit,sum,small)) : {W.rank(_,base) == Nat.mul(v,s) : Nat}
  %Equal.sym(Nat,s,Nat.mul(base,q),factor_at(32n,r,U32.to_nat(k),base,word,sum)) : {W.rank(out,base) == Nat.mul(v,_) : Nat}
  %count : {W.rank(out,base) == Nat.mul(v,Nat.mul(base,L.pow2(_))) : Nat}
  %Equal.sym(Nat,Nat.mul(v,Nat.mul(base,p)),Nat.mul(Nat.mul(v,base),p),Equal.sym(Nat,Nat.mul(Nat.mul(v,base),p),Nat.mul(v,Nat.mul(base,p)),N.mul_assoc(v,base,p))) :
    {W.rank(out,base) == _ : Nat}
  %Whole.slide_one(base,b,c,d) : {W.rank(out,base) == Nat.mul(_,p) : Nat}
  shift

def power_le(strict: Bool,+k: Nat,+h: Nat,lt: {Nat.is_lt(k,h) == strict : Bool},le: N.le(k,h)) -> N.le(L.pow2(k),L.pow2(h)):
  match strict:
    case True{}: N.le_of_lt(L.pow2(k),L.pow2(h),Field.pow2_lt(k,h,lt))
    case False{}:
      %N.le_antisymm(k,h,le,N.le_of_not_lt(k,h,lt)) : N.le(L.pow2(k),L.pow2(_))
      N.le_refl(L.pow2(k))

def across_room(+k: U32,+b: U32,+r: Nat,+count: {U32.to_nat(U32.and(k,31)) == r : Nat},fit: N.lt(r,20n),top: N.lt(U32.to_nat(b),8n)) ->
    {Field.high(32n,U32.to_nat(U32.sub(32,U32.and(k,31))),Field.word(b)) == 0n : Nat}:
  +j = U32.and(k,31)
  +m = U32.to_nat(U32.sub(32,j))
  +h = Nat.sub(32n,r)
  +r_le = N.le_of_lt(r,20n,fit)
  +le = N.le_trans(r,20n,32n,r_le,{==})
  +j_le : N.le(U32.to_nat(j),32n) = (%Equal.sym(Nat,U32.to_nat(j),r,count) : N.le(_,32n); le)
  +eq = Equal.trans(Nat,m,Nat.sub(32n,U32.to_nat(j)),h,L.u32_sub_nat(32,j,j_le),
    Equal.cong(Nat,Nat,n => Nat.sub(32n,n),U32.to_nat(j),r,count))
  +enough = Sub.remain(r,32n,3n,N.le_trans(Nat.add(r,3n),23n,32n,N.add_le_add_right(r,20n,3n,r_le),{==}))
  +bounds : N.lt(U32.to_nat(b),L.pow2(h)) =
    N.lt_of_lt_of_le(U32.to_nat(b),8n,L.pow2(h),top,power_le(Nat.is_lt(3n,h),3n,h,{==},enough))
  room_at(b,m,(%Equal.sym(Nat,m,h,eq) : N.lt(U32.to_nat(b),L.pow2(_)); bounds))

def reader_case(small: Bool,+k: U32,+base: Nat,+b: U32,+c: U32,+d: U32,+word: {L.pow2(32n) == base : Nat},
    test: {Nat.is_lt(U32.to_nat(k),32n) == small : Bool},+need: N.lt(U32.to_nat(k),52n),top: N.lt(U32.to_nat(b),8n)) ->
    {W.rank(F.W4.shl(F.W4{0,b,c,d},k),base) == Nat.mul(W.rank(F.W4{0,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  match small:
    case True{}:
      bit_case(U32.is_zero(k),k,base,0,b,c,d,test,{==},word,room_at(0,U32.to_nat(U32.sub(32,k)),Field.pow2_pos(U32.to_nat(U32.sub(32,k)))))
    case False{}:
      +n = U32.to_nat(k)
      +r = Nat.sub(n,32n)
      +sum = Equal.trans(Nat,Nat.add(32n,r),Nat.add(r,32n),n,N.add_comm(32n,r),N.sub_add_cancel(n,32n,N.le_of_not_lt(n,32n,test)))
      +r_bound = N.lt_of_add_lt_add_left(32n,r,20n,(%Equal.sym(Nat,Nat.add(32n,r),n,sum) : N.lt(_,52n); need))
      +fit = N.lt_trans(r,20n,32n,r_bound,{==})
      across(k,base,b,c,d,r,word,fit,sum,N.lt_trans(n,52n,128n,need,{==}),across_room(k,b,r,masked(k,1n,r,fit,sum),r_bound,top))

def reader(+k: U32,+base: Nat,+b: U32,+c: U32,+d: U32,word: {L.pow2(32n) == base : Nat},
    need: N.lt(U32.to_nat(k),52n),top: N.lt(U32.to_nat(b),8n)) ->
    {W.rank(F.W4.shl(F.W4{0,b,c,d},k),base) == Nat.mul(W.rank(F.W4{0,b,c,d},base),L.pow2(U32.to_nat(k))) : Nat}:
  reader_case(Nat.is_lt(U32.to_nat(k),32n),k,base,b,c,d,word,{==},need,top)
