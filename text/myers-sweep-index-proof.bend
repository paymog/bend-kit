import Base
import ./myers-coordinate-proof.bend as K
import ../lemmas/word-arithmetic-proof.bend as W
import ../lemmas/perfect.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def left_sum(+d: U32,+i: U32) -> {U32.add(U32.sub(d,i),U32.add(d,i)) == U32.add(d,d) : U32}:
  +k = U32.sub(d,i)
  %Equal.sym(U32,U32.add(d,i),U32.add(i,d),U32.add_comm(d,i)) : {U32.add(k,_) == U32.add(d,d) : U32}
  %W.u32_assoc(k,i,d) : {_ == U32.add(d,d) : U32}
  %Equal.sym(U32,U32.add(k,i),d,W.u32_sub_add(d,i)) : {U32.add(_,d) == U32.add(d,d) : U32}
  {==}

def add0(i: U32) -> {U32.add(0,i) == i : U32}:
  match i:
    case U32{+w}:
      Equal.trans(U32,U32.add(0,U32{w}),U32.add(U32{w},0),U32{w},U32.add_comm(0,U32{w}),
        Equal.cong(Word(32n),U32,x => U32{x},Word.add(32n,w,Word.zero(32n)),w,L.adc_zero(32n,w,False{})))

def lower_zero(+i: U32) -> {U32.is_eq(U32.sub(0,i),U32.sub(0,U32.add(0,i))) == True{} : Bool}:
  %Equal.sym(U32,U32.add(0,i),i,add0(i)) :
    {U32.is_eq(U32.sub(0,i),U32.sub(0,_)) == True{} : Bool}
  %Equal.sym(Bool,U32.is_eq(U32.sub(0,i),U32.sub(0,i)),Nat.is_eq(U32.to_nat(U32.sub(0,i)),U32.to_nat(U32.sub(0,i))),L.u32_is_eq_nat(U32.sub(0,i),U32.sub(0,i))) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(U32.sub(0,i)))

def nonzero_double(+w: U32,+cap: Nat,zero: {U32.add(w,w) == 0 : U32},nz: N.lt(0n,U32.to_nat(w)),pow: {cap == L.pow2(32n) : Nat},
  fit: N.lt(Nat.add(U32.to_nat(w),U32.to_nat(w)),cap)) -> Empty:
  +n = U32.to_nat(w)
  +twice = Nat.add(n,n)
  +word = U32.add(w,w)
  +e = Equal.trans(Nat,0n,U32.to_nat(word),twice,Equal.cong(U32,Nat,U32.to_nat,0,word,Equal.sym(U32,word,0,zero)),
    L.u32_add_nat(w,w,(%pow : N.lt(twice,_); fit)))
  P.ft(Equal.trans(Bool,False{},Nat.is_lt(0n,twice),True{},
    Equal.cong(Nat,Bool,x => Nat.is_lt(0n,x),0n,twice,e),N.lt_of_lt_of_le(0n,n,twice,nz,N.le_add_right(n,n))))

def eq_true(+a: U32,+b: U32,eq: {U32.is_eq(a,b) == True{} : Bool}) -> {a == b : U32}:
  L.u32_to_nat_inj(a,b,N.eq_of_is_eq(U32.to_nat(a),U32.to_nat(b),(%L.u32_is_eq_nat(a,b) : {_ == True{} : Bool}; eq)))

def lower_positive(test: Bool,+d: U32,+i: U32,+cap: Nat,
  e: {U32.is_eq(U32.sub(d,i),U32.sub(0,U32.add(d,i))) == test : Bool},nz: N.lt(0n,U32.to_nat(d)),pow: {cap == L.pow2(32n) : Nat},
  fit: N.lt(Nat.add(U32.to_nat(d),U32.to_nat(d)),cap)) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      +r = U32.add(d,i)
      +k = U32.sub(d,i)
      +b = U32.sub(0,r)
      +kb = eq_true(k,b,e)
      +zero = Equal.trans(U32,U32.add(d,d),U32.add(k,r),0,Equal.sym(U32,U32.add(k,r),U32.add(d,d),left_sum(d,i)),
        Equal.trans(U32,U32.add(k,r),U32.add(b,r),0,Equal.cong(U32,U32,x => U32.add(x,r),k,b,kb),W.u32_sub_add(0,r)))
      Empty.absurd({True{} == False{} : Bool},nonzero_double(d,cap,zero,nz,pow,fit))

def upper_positive(test: Bool,+d: U32,+i: U32,+cap: Nat,
  e: {U32.is_eq(U32.sub(d,i),U32.add(d,i)) == test : Bool},nz: N.lt(0n,U32.to_nat(i)),pow: {cap == L.pow2(32n) : Nat},
  fit: N.lt(Nat.add(U32.to_nat(i),U32.to_nat(i)),cap)) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      +r = U32.add(d,i)
      +k = U32.sub(d,i)
      +kr = eq_true(k,r,e)
      +zero = Equal.trans(U32,U32.add(i,i),U32.sub(r,k),0,Equal.sym(U32,U32.sub(r,k),U32.add(i,i),K.shift(d,i,i)),
        (%Equal.sym(U32,k,r,kr) : {U32.sub(r,_) == 0 : U32}; K.restore(0,r,r,add0(r))))
      Empty.absurd({True{} == False{} : Bool},nonzero_double(i,cap,zero,nz,pow,fit))

def next_sum(+k: U32,+d: U32,+i: U32,ki: {U32.add(k,i) == d : U32}) ->
  {U32.add(U32.add(k,2),U32.sub(i,1)) == U32.add(d,1) : U32}:
  +z = U32.sub(i,1)
  %Equal.sym(U32,U32.add(U32.add(k,2),z),U32.add(k,U32.add(2,z)),W.u32_assoc(k,2,z)) : {_ == U32.add(d,1) : U32}
  %Equal.sym(U32,U32.add(2,z),U32.add(z,2),U32.add_comm(2,z)) : {U32.add(k,_) == U32.add(d,1) : U32}
  %W.u32_assoc(z,1,1) : {U32.add(k,_) == U32.add(d,1) : U32}
  %Equal.sym(U32,U32.add(z,1),i,W.u32_sub_add(i,1)) : {U32.add(k,U32.add(_,1)) == U32.add(d,1) : U32}
  %W.u32_assoc(k,i,1) : {_ == U32.add(d,1) : U32}
  Equal.cong(U32,U32,x => U32.add(x,1),U32.add(k,i),d,ki)

def next(+d: U32,+i: U32) ->
  {U32.add(U32.sub(d,i),2) == U32.sub(U32.add(d,1),U32.sub(i,1)) : U32}:
  +k = U32.sub(d,i)
  Equal.sym(U32,U32.sub(U32.add(d,1),U32.sub(i,1)),U32.add(k,2),K.restore(U32.add(k,2),U32.add(d,1),U32.sub(i,1),next_sum(k,d,i,W.u32_sub_add(d,i))))

def upper_zero(+d: U32) -> {U32.is_eq(U32.sub(d,0),U32.add(d,0)) == True{} : Bool}:
  +right0 = Equal.trans(U32,U32.add(d,0),U32.add(0,d),d,U32.add_comm(d,0),add0(d))
  %Equal.sym(U32,U32.sub(d,0),d,K.restore(d,d,0,right0)) : {U32.is_eq(_,U32.add(d,0)) == True{} : Bool}
  %Equal.sym(U32,U32.add(d,0),d,right0) : {U32.is_eq(d,_) == True{} : Bool}
  %Equal.sym(Bool,U32.is_eq(d,d),Nat.is_eq(U32.to_nat(d),U32.to_nat(d)),L.u32_is_eq_nat(d,d)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(d))

def ne_of_eq(+a: U32,+b: U32,+expected: Bool,e: {U32.is_eq(a,b) == expected : Bool}) -> {U32.is_ne(a,b) == Bool.not(expected) : Bool}:
  Equal.cong(Bool,Bool,Bool.not,U32.is_eq(a,b),expected,e)

def advance(+d: Nat,+i: Nat) -> {U32.add(U32.sub(U32.from_nat(d),U32.from_nat(1n+i)),2) == U32.sub(U32.from_nat(1n+d),U32.from_nat(i)) : U32}:
  +w = U32.from_nat(d)
  +v = U32.from_nat(i)
  +v1 = U32.from_nat(1n+i)
  +k = U32.sub(w,v1)
  %L.u32_add_one(w) : {U32.add(k,2) == U32.sub(_,v) : U32}
  %Equal.sym(U32,v,U32.sub(v1,1),Equal.sym(U32,U32.sub(v1,1),v,
    (%L.u32_add_one(v) : {U32.sub(_,1) == v : U32}; W.u32_add_sub(v,1)))) : {U32.add(k,2) == U32.sub(U32.add(w,1),_) : U32}
  next(w,v1)
