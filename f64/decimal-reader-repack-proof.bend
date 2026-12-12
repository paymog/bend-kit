import Base
import ./f64.bend as F
import ./round-grid-proof.bend as Grid
import ./round-pack-fields-proof.bend as Pack
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ../bits/bits.bend as Bits
import ../bits/field-proof.bend as W

import bend-mathlib@0.8.0.0/nat.bend as N
# The lower slice of a word is exactly the shift-left/shift-right round trip.
def low_shift(+v: U32,+k: U32,+rest: Nat,span: {Nat.add(rest,U32.to_nat(k)) == 32n : Nat}) ->
    {U32.and(v,Bits.mask(k)) == U32.shrn(U32.shln(v,rest),rest) : U32}:
  +w = W.word(v)
  +a = U32.shln(v,rest)
  +b = U32.shrn(a,rest)
  +c = W.low(32n,U32.to_nat(k),w)
  +d = W.wshl(rest,32n,w)
  +e = W.wshr(rest,32n,d)
  +f = W.wshr(rest,32n,W.word(a))
  +eq : {W.word(b) == c : Word(32n)} = Equal.trans(Word(32n),W.word(b),f,c,W.word_shrn(rest,a),
    Equal.trans(Word(32n),f,e,c,Equal.cong(Word(32n),Word(32n),q => W.wshr(rest,32n,q),W.word(a),d,W.word_shln(rest,v)),
      W.shr_shl(32n,rest,U32.to_nat(k),w,span)))
  Equal.trans(U32,U32.and(v,Bits.mask(k)),U32{c},b,W.and_mask_word(v,k),
    Equal.sym(U32,b,U32{c},Grid.word_equal(b,U32{c},eq)))

def split(+v: U32,+k: U32,+rest: Nat,span: {Nat.add(U32.to_nat(k),rest) == 32n : Nat},reverse: {Nat.add(rest,U32.to_nat(k)) == 32n : Nat}) ->
    {U32.or(U32.shln(U32.shrn(v,U32.to_nat(k)),U32.to_nat(k)),U32.and(v,Bits.mask(k))) == v : U32}:
  +s = U32.to_nat(k)
  +h = U32.shln(U32.shrn(v,s),s)
  %Equal.sym(U32,U32.and(v,Bits.mask(k)),U32.shrn(U32.shln(v,rest),rest),low_shift(v,k,rest,reverse)) : {U32.or(h,_) == v : U32}
  W.u32_recombine_right(s,rest,v,span)

def shift_compose(+v: U32,+a: Nat,+b: Nat) -> {U32.shrn(U32.shrn(v,b),a) == U32.shrn(v,Nat.add(a,b)) : U32}:
  +w = W.word(v)
  +p = U32.shrn(v,b)
  +x = U32.shrn(p,a)
  +y = U32.shrn(v,Nat.add(a,b))
  +u = W.wshr(a,32n,W.word(p))
  +z = W.wshr(Nat.add(a,b),32n,w)
  Grid.word_equal(x,y,Equal.trans(Word(32n),W.word(x),u,W.word(y),W.word_shrn(a,p),
    Equal.trans(Word(32n),u,z,W.word(y),
      (%Equal.sym(Word(32n),W.word(p),W.wshr(b,32n,w),W.word_shrn(b,v)) : {W.wshr(a,32n,_) == z : Word(32n)}; W.wshr_add(a,b,32n,w)),
      Equal.sym(Word(32n),W.word(y),z,W.word_shrn(Nat.add(a,b),v)))))

def sign(+h: U32) -> U32:
  U32.shrn(h,31n)

def prefix(+h: U32) -> {Pack.prefix(sign(h),U.exp_word(h)) == U32.shrn(h,20n) : U32}:
  +p = U32.shrn(h,20n)
  %Equal.sym(U32,sign(h),U32.shrn(p,11n),Equal.sym(U32,U32.shrn(p,11n),sign(h),shift_compose(h,11n,20n))) :
    {U32.or(U32.shln(_,11n),U.exp_word(h)) == p : U32}
  split(p,11,21n,{==},{==})

def high(+h: U32) -> {U32.or(U32.or(U32.shln(sign(h),31n),U32.shln(U.exp_word(h),20n)),Sig.fraction(h)) == h : U32}:
  +s = sign(h)
  +e = U.exp_word(h)
  %Equal.sym(U32,U32.or(U32.shln(s,31n),U32.shln(e,20n)),U32.shln(Pack.prefix(s,e),20n),Pack.top_word(s,e)) :
    {U32.or(_,Sig.fraction(h)) == h : U32}
  %Equal.sym(U32,Pack.prefix(s,e),U32.shrn(h,20n),prefix(h)) : {U32.or(U32.shln(_,20n),Sig.fraction(h)) == h : U32}
  split(h,20,12n,{==},{==})

def exact(+h: U32,+l: U32,+a: U32,fraction: {Sig.fraction(a) == Sig.fraction(h) : U32}) ->
    {F.F64.pack(sign(h),U.exp_word(h),a,l) == F.F64{h,l} : F.F64}:
  +t = U32.or(U32.shln(sign(h),31n),U32.shln(U.exp_word(h),20n))
  %Equal.sym(U32,Sig.fraction(a),Sig.fraction(h),fraction) : {F.F64{U32.or(t,_),l} == F.F64{h,l} : F.F64}
  Equal.cong(U32,F.F64,w => F.F64{w,l},U32.or(t,Sig.fraction(h)),h,high(h))

def mask_hidden(+a: U32,+b: U32,+k: U32) ->
    {U32.and(U32.or(a,U32.shln(b,U32.to_nat(k))),Bits.mask(k)) == U32.and(a,Bits.mask(k)) : U32}:
  +n = U32.to_nat(k)
  +v = U32.shln(b,n)
  +w = W.word(a)
  +z = W.wshl(n,32n,W.word(b))
  +src = U32.or(a,v)
  +u = Word.or(32n,w,W.word(v))
  +dst = Word.or(32n,w,z)
  +src_eq = Equal.trans(Word(32n),W.word(src),u,dst,W.word_or(a,v),
    Equal.cong(Word(32n),Word(32n),t => Word.or(32n,w,t),W.word(v),z,W.word_shln(n,b)))
  +l = W.low(32n,n,w)
  +m = W.low(32n,n,W.word(src))
  +same = Equal.trans(Word(32n),m,W.low(32n,n,dst),l,
    Equal.cong(Word(32n),Word(32n),t => W.low(32n,n,t),W.word(src),dst,src_eq),W.low_or_shift(32n,n,n,w,W.word(b),N.le_refl(n)))
  Equal.trans(U32,U32.and(src,Bits.mask(k)),U32{m},U32.and(a,Bits.mask(k)),W.and_mask_word(src,k),
    Equal.trans(U32,U32{m},U32{l},U32.and(a,Bits.mask(k)),Equal.cong(Word(32n),U32,t => U32{t},m,l,same),
      Equal.sym(U32,U32.and(a,Bits.mask(k)),U32{l},W.and_mask_word(a,k))))

def mask_stable(+v: U32,+k: U32) -> {U32.and(U32.and(v,Bits.mask(k)),Bits.mask(k)) == U32.and(v,Bits.mask(k)) : U32}:
  +x = W.low(32n,U32.to_nat(k),W.word(v))
  +a = U32.and(v,Bits.mask(k))
  %Equal.sym(U32,a,U32{x},W.and_mask_word(v,k)) :
    {U32.and(_,Bits.mask(k)) == U32.and(v,Bits.mask(k)) : U32}
  Equal.trans(U32,U32.and(U32{x},Bits.mask(k)),U32{W.low(32n,U32.to_nat(k),x)},a,W.and_mask_word(U32{x},k),
    Equal.trans(U32,U32{W.low(32n,U32.to_nat(k),x)},U32{x},a,
      Equal.cong(Word(32n),U32,t => U32{t},W.low(32n,U32.to_nat(k),x),x,W.low_idem(32n,U32.to_nat(k),W.word(v))),
      Equal.sym(U32,a,U32{x},W.and_mask_word(v,k))))

def fraction_stable(+h: U32) -> {Sig.fraction(Sig.fraction(h)) == Sig.fraction(h) : U32}:
  mask_stable(h,20)

def normal(+h: U32,+l: U32) -> {F.F64.pack(sign(h),U.exp_word(h),U.sig_word(h),l) == F.F64{h,l} : F.F64}:
  exact(h,l,U.sig_word(h),Equal.trans(U32,Sig.fraction(U.sig_word(h)),Sig.fraction(Sig.fraction(h)),Sig.fraction(h),
    mask_hidden(Sig.fraction(h),1,20),fraction_stable(h)))

def low(+h: U32,+l: U32,zero_exp: {U.exp_word(h) == 0 : U32}) ->
    {F.F64.pack(sign(h),0,Sig.fraction(h),l) == F.F64{h,l} : F.F64}:
  %zero_exp : {F.F64.pack(sign(h),_,Sig.fraction(h),l) == F.F64{h,l} : F.F64}
  exact(h,l,Sig.fraction(h),fraction_stable(h))
