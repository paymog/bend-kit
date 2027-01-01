import Base
import ./decimal-limb-proof.bend as Half
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def join(+hi: U32,+lo: U32,+k: U32) -> U32:
  U32.or(U32.shln(hi,U32.to_nat(k)),lo)

def low_word(+w: U32,+k: U32) -> {Half.lower(w,k) == Word.to_nat(32n,F.low(32n,U32.to_nat(k),F.word(w))) : Nat}:
  Equal.cong(U32,Nat,U32.to_nat,U32.and(w,Bits.mask(k)),U32{F.low(32n,U32.to_nat(k),F.word(w))},F.and_mask_word(w,k))

def lo_native(+hi: U32,+lo: U32,+k: U32) -> {Half.lower(join(hi,lo,k),k) == Half.lower(lo,k) : Nat}:
  +n = U32.to_nat(k)
  +h = U32.shln(hi,n)
  +q = U32.or(lo,h)
  +x = F.word(lo)
  +y = F.word(hi)
  %Equal.sym(U32,join(hi,lo,k),q,F.u32_or_comm(h,lo)) : {Half.lower(_,k) == Half.lower(lo,k) : Nat}
  %Equal.sym(Nat,Half.lower(q,k),Word.to_nat(32n,F.low(32n,n,F.word(q))),low_word(q,k)) : {_ == Half.lower(lo,k) : Nat}
  %Equal.sym(Nat,Half.lower(lo,k),Word.to_nat(32n,F.low(32n,n,x)),low_word(lo,k)) :
    {Word.to_nat(32n,F.low(32n,n,F.word(q))) == _ : Nat}
  %Equal.sym(Word(32n),F.word(q),Word.or(32n,x,F.word(h)),F.word_or(lo,h)) :
    {Word.to_nat(32n,F.low(32n,n,_)) == Word.to_nat(32n,F.low(32n,n,x)) : Nat}
  %Equal.sym(Word(32n),F.word(h),F.wshl(n,32n,y),F.word_shln(n,hi)) :
    {Word.to_nat(32n,F.low(32n,n,Word.or(32n,x,_))) == Word.to_nat(32n,F.low(32n,n,x)) : Nat}
  Equal.cong(Word(32n),Nat,w => Word.to_nat(32n,w),F.low(32n,n,Word.or(32n,x,F.wshl(n,32n,y))),F.low(32n,n,x),
    F.low_or_shift(32n,n,n,x,y,N.le_refl(n)))

def lo_exact(+hi: U32,+lo: U32,+k: U32,+base: Nat,eq: {L.pow2(U32.to_nat(k)) == base : Nat},bits: N.le(U32.to_nat(k),32n),small: N.lt(U32.to_nat(lo),base)) ->
    {Half.lower(join(hi,lo,k),k) == U32.to_nat(lo) : Nat}:
  +value = U32.to_nat(lo)
  Equal.trans(Nat,Half.lower(join(hi,lo,k),k),Half.lower(lo,k),value,lo_native(hi,lo,k),
    Equal.trans(Nat,Half.lower(lo,k),Nat.mod(value,base),value,Half.lower_mod(lo,k,base,bits,eq),N.mod_eq_of_lt(value,base,small)))

def shift_exact(+h: U32,+k: U32,+b: Nat,+cap: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},width: {L.pow2(32n) == cap : Nat},
    space: N.lt(Nat.mul(U32.to_nat(h),b),cap)) -> {U32.to_nat(U32.shln(h,U32.to_nat(k))) == Nat.mul(U32.to_nat(h),b) : Nat}:
  %base : {U32.to_nat(U32.shln(h,U32.to_nat(k))) == Nat.mul(U32.to_nat(h),_) : Nat}
  F.shln_nat(h,U32.to_nat(k),(%Equal.sym(Nat,L.pow2(U32.to_nat(k)),b,base) : N.lt(Nat.mul(U32.to_nat(h),_),L.pow2(32n));
    %Equal.sym(Nat,L.pow2(32n),cap,width) : N.lt(Nat.mul(U32.to_nat(h),b),_); space))

def hi_word(+hi: U32,+k: U32,+b: Nat,base: {L.pow2(U32.to_nat(k)) == b : Nat},+pos: N.lt(0n,b),
    exact: {U32.to_nat(U32.shln(hi,U32.to_nat(k))) == Nat.mul(U32.to_nat(hi),b) : Nat}) ->
    {U32.shrn(U32.shln(hi,U32.to_nat(k)),U32.to_nat(k)) == hi : U32}:
  +h = U32.shln(hi,U32.to_nat(k))
  +u = U32.to_nat(hi)
  +hn = U32.to_nat(h)
  L.u32_to_nat_inj(U32.shrn(h,U32.to_nat(k)),hi,
    Equal.trans(Nat,Half.upper(h,k),Nat.div(hn,b),u,Half.upper_div(h,k,b,base),
      Equal.sym(Nat,u,Nat.div(hn,b),L.div_unique(b,u,0n,hn,pos,pos,
        Equal.trans(Nat,Nat.add(Nat.mul(u,b),0n),Nat.mul(u,b),hn,N.add_zero(Nat.mul(u,b)),Equal.sym(Nat,hn,Nat.mul(u,b),exact))))))

def lo_shift_zero(+lo: U32,+k: U32,+b: Nat,base: {L.pow2(U32.to_nat(k)) == b : Nat},pos: N.lt(0n,b),small: N.lt(U32.to_nat(lo),b)) ->
    {U32.shrn(lo,U32.to_nat(k)) == 0 : U32}:
  +v = U32.to_nat(lo)
  L.u32_to_nat_inj(U32.shrn(lo,U32.to_nat(k)),0,
    Equal.trans(Nat,Half.upper(lo,k),Nat.div(v,b),0n,Half.upper_div(lo,k,b,base),
      Equal.sym(Nat,0n,Nat.div(v,b),L.div_unique(b,0n,v,v,pos,small,{==}))))

def hi_exact(+hi: U32,+lo: U32,+k: U32,+b: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},+pos: N.lt(0n,b),small: N.lt(U32.to_nat(lo),b),
    shifted: {U32.to_nat(U32.shln(hi,U32.to_nat(k))) == Nat.mul(U32.to_nat(hi),b) : Nat}) ->
    {Half.upper(join(hi,lo,k),k) == U32.to_nat(hi) : Nat}:
  +n = U32.to_nat(k)
  +h = U32.shln(hi,n)
  %Equal.sym(U32,U32.shrn(join(hi,lo,k),n),U32.or(U32.shrn(h,n),U32.shrn(lo,n)),F.shrn_or(n,h,lo)) :
    {U32.to_nat(_) == U32.to_nat(hi) : Nat}
  %Equal.sym(U32,U32.shrn(h,n),hi,hi_word(hi,k,b,base,pos,shifted)) : {U32.to_nat(U32.or(_,U32.shrn(lo,n))) == U32.to_nat(hi) : Nat}
  %Equal.sym(U32,U32.shrn(lo,n),0,lo_shift_zero(lo,k,b,base,pos,small)) : {U32.to_nat(U32.or(hi,_)) == U32.to_nat(hi) : Nat}
  Equal.trans(Nat,U32.to_nat(U32.or(hi,0)),U32.to_nat(U32.or(0,hi)),U32.to_nat(hi),
    Equal.cong(U32,Nat,U32.to_nat,U32.or(hi,0),U32.or(0,hi),F.u32_or_comm(hi,0)),
    Equal.cong(U32,Nat,U32.to_nat,U32.or(0,hi),hi,F.u32_zero_or(hi)))

def join_nat(+hi: U32,+lo: U32,+k: U32,+b: Nat,+base: {L.pow2(U32.to_nat(k)) == b : Nat},+bits: N.le(U32.to_nat(k),32n),
    pos: N.lt(0n,b),+small: N.lt(U32.to_nat(lo),b),shifted: {U32.to_nat(U32.shln(hi,U32.to_nat(k))) == Nat.mul(U32.to_nat(hi),b) : Nat}) ->
    {Nat.add(Nat.mul(U32.to_nat(hi),b),U32.to_nat(lo)) == U32.to_nat(join(hi,lo,k)) : Nat}:
  +q = join(hi,lo,k)
  %hi_exact(hi,lo,k,b,base,pos,small,shifted) : {Nat.add(Nat.mul(_,b),U32.to_nat(lo)) == U32.to_nat(q) : Nat}
  %lo_exact(hi,lo,k,b,base,bits,small) : {Nat.add(Nat.mul(Half.upper(q,k),b),_) == U32.to_nat(q) : Nat}
  Half.split(q,k,b,bits,base)
