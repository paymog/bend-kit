import Base
import ./f64.bend as F
import ./round-rank-proof.bend as R
import ./round-significand-proof.bend as S
import ./round-unit-add-proof.bend as U
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def upper_at(+hi: U32, +m: Nat,
    e: {Nat.add(Nat.mul(W.high(32n,20n,W.word(hi)),m),Word.to_nat(32n,W.low(32n,20n,W.word(hi)))) == Word.to_nat(32n,W.word(hi)) : Nat}) ->
    {U32.to_nat(hi) == Nat.add(Nat.mul(U32.to_nat(U32.shrn(hi,20n)),m),U32.to_nat(S.fraction(hi))) : Nat}:
  %W.word_nat(hi) : {_ == Nat.add(Nat.mul(U32.to_nat(U32.shrn(hi,20n)),m),U32.to_nat(S.fraction(hi))) : Nat}
  %Equal.sym(Nat,U32.to_nat(U32.shrn(hi,20n)),W.high(32n,20n,W.word(hi)),W.shrn_high(20n,hi)) :
    {Word.to_nat(32n,W.word(hi)) == Nat.add(Nat.mul(_,m),U32.to_nat(S.fraction(hi))) : Nat}
  %Equal.sym(Nat,U32.to_nat(S.fraction(hi)),Word.to_nat(32n,W.low(32n,20n,W.word(hi))),S.fraction_value(hi)) :
    {Word.to_nat(32n,W.word(hi)) == Nat.add(Nat.mul(W.high(32n,20n,W.word(hi)),m),_) : Nat}
  Equal.sym(Nat,Nat.add(Nat.mul(W.high(32n,20n,W.word(hi)),m),Word.to_nat(32n,W.low(32n,20n,W.word(hi)))),Word.to_nat(32n,W.word(hi)),e)

def upper(+hi: U32) -> {U32.to_nat(hi) == Nat.add(Nat.mul(U32.to_nat(U32.shrn(hi,20n)),L.pow2(20n)),U32.to_nat(S.fraction(hi))) : Nat}:
  upper_at(hi,L.pow2(20n),W.low_high(32n,20n,W.word(hi)))

def combine (+p: Nat, +f: Nat, +l: Nat, +up: Nat, +base: Nat, +unit: Nat, +wide: Nat, +raw: Nat,
    eu: {up == Nat.add(Nat.mul(p,unit),f) : Nat}, er: {raw == Nat.add(Nat.mul(up,base),l) : Nat}, ew: {wide == Nat.mul(unit,base) : Nat}) ->
    {raw == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(f,base),l)) : Nat}:
  %Equal.sym(Nat,raw,Nat.add(Nat.mul(up,base),l),er) : {_ == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(f,base),l)) : Nat}
  %Equal.sym(Nat,up,Nat.add(Nat.mul(p,unit),f),eu) : {Nat.add(Nat.mul(_,base),l) == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(f,base),l)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(Nat.mul(p,unit),f),base),Nat.add(Nat.mul(Nat.mul(p,unit),base),Nat.mul(f,base)),N.add_mul(Nat.mul(p,unit),f,base)) :
    {Nat.add(_,l) == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(f,base),l)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.mul(p,unit),base),Nat.mul(p,Nat.mul(unit,base)),N.mul_assoc(p,unit,base)) :
    {Nat.add(Nat.add(_,Nat.mul(f,base)),l) == Nat.add(Nat.mul(p,wide),Nat.add(Nat.mul(f,base),l)) : Nat}
  %Equal.sym(Nat,wide,Nat.mul(unit,base),ew) : {Nat.add(Nat.add(Nat.mul(p,Nat.mul(unit,base)),Nat.mul(f,base)),l) == Nat.add(Nat.mul(p,_),Nat.add(Nat.mul(f,base),l)) : Nat}
  N.add_assoc(Nat.mul(p,Nat.mul(unit,base)),Nat.mul(f,base),l)

def combined_power() -> {L.pow2(Nat.add(20n,32n)) == Nat.mul(L.pow2(20n),L.pow2(32n)) : Nat}:
  W.pow2_add(20n,32n)

def fields(+hi: U32, +lo: U32) ->
    {R.rank(F.F64{hi,lo}) == Nat.add(Nat.mul(U32.to_nat(U32.shrn(hi,20n)),L.pow2(Nat.add(20n,32n))),
      Nat.add(Nat.mul(U32.to_nat(S.fraction(hi)),L.pow2(32n)),U32.to_nat(lo))) : Nat}:
  combine(U32.to_nat(U32.shrn(hi,20n)),U32.to_nat(S.fraction(hi)),U32.to_nat(lo),U32.to_nat(hi),L.pow2(32n),L.pow2(20n),L.pow2(Nat.add(20n,32n)),R.rank(F.F64{hi,lo}),
    upper(hi),R.rank_value(hi,lo),combined_power())

def hidden(+base: Nat, +h: Nat, +a: Nat, +f: Nat, +b: Nat, +unit: Nat, e: {a == Nat.add(h,f) : Nat}, u: {unit == Nat.mul(h,base) : Nat}) ->
    {Nat.add(Nat.mul(a,base),b) == Nat.add(unit,Nat.add(Nat.mul(f,base),b)) : Nat}:
  %Equal.sym(Nat,a,Nat.add(h,f),e) : {Nat.add(Nat.mul(_,base),b) == Nat.add(unit,Nat.add(Nat.mul(f,base),b)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(h,f),base),Nat.add(Nat.mul(h,base),Nat.mul(f,base)),N.add_mul(h,f,base)) :
    {Nat.add(_,b) == Nat.add(unit,Nat.add(Nat.mul(f,base),b)) : Nat}
  %Equal.sym(Nat,unit,Nat.mul(h,base),u) : {Nat.add(Nat.add(Nat.mul(h,base),Nat.mul(f,base)),b) == Nat.add(_,Nat.add(Nat.mul(f,base),b)) : Nat}
  N.add_assoc(Nat.mul(h,base),Nat.mul(f,base),b)

def sig(+h: U32, +l: U32) ->
    {Nat.add(Nat.mul(U32.to_nat(U.sig_word(h)),L.pow2(32n)),U32.to_nat(l)) ==
      Nat.add(L.pow2(Nat.add(20n,32n)),Nat.add(Nat.mul(U32.to_nat(S.fraction(h)),L.pow2(32n)),U32.to_nat(l))) : Nat}:
  hidden(L.pow2(32n),L.pow2(20n),U32.to_nat(U.sig_word(h)),U32.to_nat(S.fraction(h)),U32.to_nat(l),L.pow2(Nat.add(20n,32n)),S.sig_value(h),combined_power())
