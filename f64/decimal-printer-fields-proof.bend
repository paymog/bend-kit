import Base
import ./f64.bend as F
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./trunc-proof.bend as Trunc
import ./decimal-positive-cut-proof.bend as Min
import ./decimal-limb-proof.bend as Big
import ./decimal-read-proof.bend as Read
import ./decimal-printer-offset-proof.bend as Max
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent(+w: U32) -> U32: U32.and(U32.shrn(w,20n),2047)
def high(+w: U32) -> U32: U32.or(Sig.fraction(w),U32.shln(U32.min(exponent(w),1),20n))
def biased(+w: U32) -> U32: U32.max(exponent(w),1)
def near(+w: U32,+lo: U32) -> Bool: Bool.and(Bool.and(U32.is_zero(Sig.fraction(w)),U32.is_zero(lo)),U32.is_gt(exponent(w),1))

def zero_eq(+x: U32,h: N.lt(U32.to_nat(x),1n)) -> {x == 0 : U32}:
  +p = U32.to_nat(x)
  L.u32_to_nat_inj(x,0,N.le_antisymm(p,0n,N.le_of_lt_succ(p,0n,h),N.zero_le(p)))

def zero_or(w: U32) -> {U32.or(w,0) == w : U32}:
  match w:
    case U32{+bits}: Equal.cong(Word(32n),U32,j => U32{j},Word.or(32n,bits,Word.zero(32n)),bits,Field.word_or_zero(32n,bits))

def not_max(before: Bool,+w: U32,test: {Nat.is_lt(U32.to_nat(w),2047n) == before : Bool},bound: N.le(U32.to_nat(w),2047n),
    different: {U32.is_eq(w,2047) == False{} : Bool}) -> N.le(U32.to_nat(w),2046n):
  match before:
    case True{}: N.le_of_lt_succ(U32.to_nat(w),2046n,test)
    case False{}:
      +n = U32.to_nat(w)
      +eq = L.u32_to_nat_inj(w,2047,N.le_antisymm(n,2047n,bound,N.le_of_not_lt(n,2047n,test)))
      Empty.absurd(N.le(n,2046n),Trunc.false_true(Equal.trans(Bool,False{},U32.is_eq(w,2047),True{},
        Equal.sym(Bool,U32.is_eq(w,2047),False{},different),Equal.cong(U32,Bool,j => U32.is_eq(j,2047),w,2047,eq))))

def exp_room(+w: U32,finite: {U32.is_eq(exponent(w),2047) == False{} : Bool}) -> N.le(U32.to_nat(exponent(w)),2046n):
  +z = U32.shrn(w,20n)
  +n = U32.to_nat(exponent(w))
  not_max(Nat.is_lt(n,2047n),exponent(w),{==},N.le_of_lt_succ(n,2047n,
    Big.low_bound(z,11,11n,2047,{==},{==})),finite)

type FieldProof<-w: U32,-tiny: Bool> is Data:
  FieldProof{high_lt: N.lt(U32.to_nat(high(w)),L.pow2(21n)),bias: N.le(U32.to_nat(biased(w)),2046n),
    significand: {high(w) == Bool.pick(U32,tiny,Sig.fraction(w),U.sig_word(w)) : U32}}

def drop_bound(+w: U32,eq: {high(w) == Sig.fraction(w) : U32}) -> N.lt(U32.to_nat(high(w)),L.pow2(21n)):
  +n = U32.to_nat(Sig.fraction(w))
  %Equal.sym(U32,high(w),Sig.fraction(w),eq) : N.lt(U32.to_nat(_),L.pow2(21n))
  N.lt_trans(n,L.pow2(20n),L.pow2(21n),Sig.fraction_room(w),Field.pow2_lt(20n,21n,{==}))

def normal_bound(+w: U32,eq: {high(w) == U.sig_word(w) : U32},proof: N.le(L.pow2(20n),U32.to_nat(U.sig_word(w))) & N.lt(U32.to_nat(U.sig_word(w)),L.pow2(21n))) ->
    N.lt(U32.to_nat(high(w)),L.pow2(21n)):
  (_,fit) = proof
  %Equal.sym(U32,high(w),U.sig_word(w),eq) : N.lt(U32.to_nat(_),L.pow2(21n))
  fit

def fields(tiny: Bool,+w: U32,cond: {U32.is_lt(exponent(w),1) == tiny : Bool},bound: N.le(U32.to_nat(exponent(w)),2046n),
    minimum: {U32.min(exponent(w),1) == Bool.pick(U32,tiny,exponent(w),1) : U32},maximum: {biased(w) == Bool.pick(U32,tiny,1,exponent(w)) : U32}) -> FieldProof<w,tiny>:
  match tiny:
    case False{}:
      +e : {high(w) == U.sig_word(w) : U32} = (%Equal.sym(U32,U32.min(exponent(w),1),1,minimum) : {U32.or(Sig.fraction(w),U32.shln(_,20n)) == U.sig_word(w) : U32}; {==})
      FieldProof{normal_bound(w,e,Sig.sig_range(w)),(%Equal.sym(U32,biased(w),exponent(w),maximum) : N.le(U32.to_nat(_),2046n); bound),e}
    case True{}:
      +tiny_word = zero_eq(exponent(w),(%L.u32_is_lt_nat(exponent(w),1) : {_ == True{} : Bool}; cond))
      +e : {high(w) == Sig.fraction(w) : U32} = (%Equal.sym(U32,U32.min(exponent(w),1),exponent(w),minimum) : {U32.or(Sig.fraction(w),U32.shln(_,20n)) == Sig.fraction(w) : U32};
        %Equal.sym(U32,exponent(w),0,tiny_word) : {U32.or(Sig.fraction(w),U32.shln(_,20n)) == Sig.fraction(w) : U32}; zero_or(Sig.fraction(w)))
      FieldProof{drop_bound(w,e),(%Equal.sym(U32,biased(w),1,maximum) : N.le(U32.to_nat(_),2046n); {==}),e}

def exact(+w: U32,finite: {U32.is_eq(exponent(w),2047) == False{} : Bool}) -> FieldProof<w,U32.is_lt(exponent(w),1)>:
  fields(U32.is_lt(exponent(w),1),w,{==},exp_room(w,finite),Min.min_pick(exponent(w),1),Max.max_pick(exponent(w),1))

def greater(c: Cmp,h: {Cmp.is_gt(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: Empty.absurd({True{} == False{} : Bool},Trunc.false_true(h))
    case EQ{}: {==}
    case GT{}: {==}

def near_words(+w: U32,+lo: U32,gt: {U32.is_gt(exponent(w),1) == True{} : Bool},
    zero: {U32.is_zero(Sig.fraction(w)) == True{} : Bool} & {U32.is_zero(lo) == True{} : Bool}) ->
    {high(w) == 1048576 : U32} & {lo == 0 : U32}:
  (fz,lz) = zero
  +e = exponent(w)
  +m = U32.min(e,1)
  +lt = greater(U32.cmp(e,1),gt)
  +me : {m == 1 : U32} = Equal.trans(U32,m,Bool.pick(U32,U32.is_lt(e,1),e,1),1,Min.min_pick(e,1),
    Equal.cong(Bool,U32,b => Bool.pick(U32,b,e,1),U32.is_lt(e,1),False{},lt))
  ((%Equal.sym(U32,Sig.fraction(w),0,Packed.u32_eq_true(Sig.fraction(w),0,fz)) : {U32.or(_,U32.shln(m,20n)) == 1048576 : U32};
    %Equal.sym(U32,m,1,me) : {U32.or(0,U32.shln(_,20n)) == 1048576 : U32}; {==}),Packed.u32_eq_true(lo,0,lz))

def near_cases(+w: U32,+lo: U32,
    all: {Bool.and(U32.is_zero(Sig.fraction(w)),U32.is_zero(lo)) == True{} : Bool} & {U32.is_gt(exponent(w),1) == True{} : Bool}) ->
    {high(w) == 1048576 : U32} & {lo == 0 : U32}:
  (zero,gt) = all
  near_words(w,lo,gt,Read.inside(U32.is_zero(Sig.fraction(w)),U32.is_zero(lo),zero))

def near_exact(+w: U32,+lo: U32,test: {near(w,lo) == True{} : Bool}) -> {high(w) == 1048576 : U32} & {lo == 0 : U32}:
  near_cases(w,lo,Read.inside(Bool.and(U32.is_zero(Sig.fraction(w)),U32.is_zero(lo)),U32.is_gt(exponent(w),1),test))
