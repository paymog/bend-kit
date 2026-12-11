import Base
import ./round-unit-add-proof.bend as U
import ./round-field-proof.bend as J
import ../bits/field-proof.bend as W
import ../bits/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def fraction(w: U32) -> U32:
  U32.and(w,1048575)

def fraction_value(+w: U32) -> {U32.to_nat(fraction(w)) == Word.to_nat(32n,W.low(32n,20n,W.word(w))) : Nat}:
  Equal.cong(U32,Nat,U32.to_nat,fraction(w),U32{W.low(32n,20n,W.word(w))},W.and_mask_word(w,20))

def mask_room(+w: U32, +n: U32) -> N.lt(U32.to_nat(U32.and(w,Bits.mask(n))),L.pow2(U32.to_nat(n))):
  %Equal.sym(U32,U32.and(w,Bits.mask(n)),U32{W.low(32n,U32.to_nat(n),W.word(w))},W.and_mask_word(w,n)) :
    N.lt(U32.to_nat(_),L.pow2(U32.to_nat(n)))
  %W.word_nat(U32{W.low(32n,U32.to_nat(n),W.word(w))}) : N.lt(_,L.pow2(U32.to_nat(n)))
  W.low_lt(32n,U32.to_nat(n),W.word(w))

def frac_bound(+f: U32, +e: U32, +n: Nat, +m: Nat,
    hf: {f == e : U32}, he: {n == m : Nat}, h: N.lt(U32.to_nat(e),L.pow2(m))) -> N.lt(U32.to_nat(f),L.pow2(n)):
  %Equal.sym(U32,f,e,hf) : N.lt(U32.to_nat(_),L.pow2(n))
  %Equal.sym(Nat,n,m,he) : N.lt(U32.to_nat(e),L.pow2(_))
  h

def fraction_room(+w: U32) -> N.lt(U32.to_nat(fraction(w)),L.pow2(20n)):
  frac_bound(fraction(w),U32.and(w,Bits.mask(20)),20n,U32.to_nat(20),{==},{==},mask_room(w,20))

def sig_from_word(+w: Word(32n), +h: Nat,
    e: {Word.to_nat(32n,Word.or(32n,W.low(32n,20n,w),W.power(32n,20n))) == Nat.add(h,Word.to_nat(32n,W.low(32n,20n,w))) : Nat}) ->
    {U32.to_nat(U.sig_word(U32{w})) == Nat.add(h,U32.to_nat(fraction(U32{w}))) : Nat}:
  %Equal.sym(U32,fraction(U32{w}),U32{W.low(32n,20n,w)},W.and_mask_word(U32{w},20)) :
    {U32.to_nat(U32.or(_,1048576)) == Nat.add(h,U32.to_nat(_)) : Nat}
  e

def sig_value(+w: U32) -> {U32.to_nat(U.sig_word(w)) == Nat.add(L.pow2(20n),U32.to_nat(fraction(w))) : Nat}:
  match w:
    case U32{+p}:
      sig_from_word(p,L.pow2(20n),J.insert(32n,20n,p,{==}))

def room(+k: Nat, +a: Nat, +lo: Nat, eq: {a == Nat.add(L.pow2(k),lo) : Nat}, h: N.lt(lo,L.pow2(k))) ->
    N.le(L.pow2(k),a) & N.lt(a,L.pow2(1n+k)):
  +lim = L.pow2(k)
  %Equal.sym(Nat,a,Nat.add(lim,lo),eq) : N.le(lim,_) & N.lt(_,L.pow2(1n+k))
  (N.le_add_right(lim,lo),
    (%N.double_eq_add_sym(lim) : N.lt(Nat.add(lim,lo),_); N.add_lt_add_left(lo,lim,lim,h)))

def sig_range(+w: U32) -> N.le(L.pow2(20n),U32.to_nat(U.sig_word(w))) & N.lt(U32.to_nat(U.sig_word(w)),L.pow2(21n)):
  room(20n,U32.to_nat(U.sig_word(w)),U32.to_nat(fraction(w)),sig_value(w),fraction_room(w))
