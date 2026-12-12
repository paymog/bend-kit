import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./mul-round-model.bend as R
import ./mul-unpack-proof.bend as Parts
import ./mul-operand-proof.bend as Operand
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-printer-packed-proof.bend as Packed
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as Field
import ../bytes/append-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def eq_comm(+x: U32,+y: U32) -> {U32.is_eq(x,y) == U32.is_eq(y,x) : Bool}:
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  Equal.trans(Bool,U32.is_eq(x,y),Nat.is_eq(a,b),U32.is_eq(y,x),L.u32_is_eq_nat(x,y),
    Equal.trans(Bool,Nat.is_eq(a,b),Nat.is_eq(b,a),U32.is_eq(y,x),N.is_eq_comm(a,b),
      Equal.sym(Bool,U32.is_eq(y,x),Nat.is_eq(b,a),L.u32_is_eq_nat(y,x))))

def zero_at(neg: Bool,+sa: U32,+sb: U32,flag: {U32.is_eq(sa,1) == neg : Bool}) ->
    {F.F64.zero.sign(F.u01(Bool.and(U32.is_eq(sa,sb),neg))) == F.F64.zero.sign(F.u01(Bool.and(neg,U32.is_eq(sb,1)))) : F.F64}:
  match neg:
    case False{}:
      %Equal.sym(Bool,Bool.and(U32.is_eq(sa,sb),False{}),False{},Field.and_false(U32.is_eq(sa,sb))) : {F.F64.zero.sign(F.u01(_)) == F.F64.zero.sign(0) : F.F64}
      {==}
    case True{}:
      %Equal.sym(U32,sa,1,W.u32_eq_true(sa,1,flag)) : {F.F64.zero.sign(F.u01(Bool.and(U32.is_eq(_,sb),True{}))) == F.F64.zero.sign(F.u01(U32.is_eq(sb,1))) : F.F64}
      %Equal.sym(Bool,Bool.and(U32.is_eq(1,sb),True{}),U32.is_eq(1,sb),Field.and_true(U32.is_eq(1,sb))) : {F.F64.zero.sign(F.u01(_)) == F.F64.zero.sign(F.u01(U32.is_eq(sb,1))) : F.F64}
      Equal.cong(Bool,F.F64,p => F.F64.zero.sign(F.u01(p)),U32.is_eq(1,sb),U32.is_eq(sb,1),eq_comm(1,sb))

def zero_exact(+sa: U32,+sb: U32) -> {F.F64.zero.sign(F.u01(Bool.and(U32.is_eq(sa,sb),U32.is_eq(sa,1)))) == M.zeros(sa,sb) : F.F64}:
  zero_at(U32.is_eq(sa,1),sa,sb,{==})

def is_finite(c: F.Cls) -> Bool:
  match c:
    case F.Fin{}: True{}
    case _: False{}

def class_finite_at(big: Bool,empty: Bool,p: {R.class_at(big,empty) == F.Fin{} : F.Cls}) -> {big == False{} : Bool}:
  match big empty:
    case False{} _: {==}
    case True{} True{}: Empty.absurd({True{} == False{} : Bool},T.false_true(Equal.cong(F.Cls,Bool,is_finite,F.Inf{},F.Fin{},p)))
    case True{} False{}: Empty.absurd({True{} == False{} : Bool},T.false_true(Equal.cong(F.Cls,Bool,is_finite,F.Nan{},F.Fin{},p)))

def finite_flag(+h: U32,+l: U32,p: {R.class(h,l) == F.Fin{} : F.Cls}) -> {R.exponent_all(h) == False{} : Bool}:
  class_finite_at(R.exponent_all(h),R.empty_fraction(h,l),p)

def FiniteNonzero(+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32) -> Type:
  {R.exponent_all(ah) == False{} : Bool} -> {R.exponent_all(bh) == False{} : Bool} ->
  {Packed.zero(ah,al) == False{} : Bool} -> {Packed.zero(bh,bl) == False{} : Bool} ->
  M.finite(False{},False{},ah,al,bh,bl,Bits.sign(ah),Bits.sign(bh),base,bias,F.add.fin(Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl)))

def NativeFinite(za: Bool,zb: Bool,+ah: U32,+al: U32,+bh: U32,+bl: U32) -> F.F64:
  F.add.fin.z(Bool.not(za),Bool.not(zb),F.F64{ah,al},F.F64{bh,bl},Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl))

def finite_zero(za: Bool,zb: Bool,+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    af: {R.exponent_all(ah) == False{} : Bool},bf: {R.exponent_all(bh) == False{} : Bool},az: {Packed.zero(ah,al) == za : Bool},bz: {Packed.zero(bh,bl) == zb : Bool},
    nonzero: FiniteNonzero(base,bias,ah,al,bh,bl)) -> M.finite(za,zb,ah,al,bh,bl,Bits.sign(ah),Bits.sign(bh),base,bias,NativeFinite(za,zb,ah,al,bh,bl)):
  match za zb:
    case True{} True{}: zero_exact(Bits.sign(ah),Bits.sign(bh))
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}:
      +s = Bits.sign(ah)
      +t = Bits.sign(bh)
      +native = NativeFinite(False{},False{},ah,al,bh,bl)
      +fin = F.add.fin(s,Parts.exponent(ah),Parts.mantissa(ah,al),t,Parts.exponent(bh),Parts.mantissa(bh,bl))
      +eq : {native == fin : F.F64} = {==}
      %Equal.sym(F.F64,native,fin,eq) : M.finite(False{},False{},ah,al,bh,bl,s,t,base,bias,_)
      nonzero(af,bf,az,bz)

def from_finite(+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    af: {R.exponent_all(ah) == False{} : Bool},bf: {R.exponent_all(bh) == False{} : Bool},
    an: {F.W2.nz(Parts.mantissa(ah,al)) == Bool.not(Packed.zero(ah,al)) : Bool},bn: {F.W2.nz(Parts.mantissa(bh,bl)) == Bool.not(Packed.zero(bh,bl)) : Bool},
    nonzero: FiniteNonzero(base,bias,ah,al,bh,bl)) ->
    M.classes(F.Fin{},F.Fin{},ah,al,bh,bl,base,bias,F.add.both(F.F64{ah,al},F.F64{bh,bl},Parts.parts(F.Fin{},ah,al),Parts.parts(F.Fin{},bh,bl))):
  +za = Packed.zero(ah,al)
  +zb = Packed.zero(bh,bl)
  +sa = Bits.sign(ah)
  +sb = Bits.sign(bh)
  +a = Parts.mantissa(ah,al)
  +b = Parts.mantissa(bh,bl)
  %Equal.sym(Bool,F.W2.nz(a),Bool.not(za),an) : M.finite(za,zb,ah,al,bh,bl,sa,sb,base,bias,F.add.fin.z(_,F.W2.nz(b),F.F64{ah,al},F.F64{bh,bl},sa,Parts.exponent(ah),a,sb,Parts.exponent(bh),b))
  %Equal.sym(Bool,F.W2.nz(b),Bool.not(zb),bn) : M.finite(za,zb,ah,al,bh,bl,sa,sb,base,bias,F.add.fin.z(Bool.not(za),_,F.F64{ah,al},F.F64{bh,bl},sa,Parts.exponent(ah),a,sb,Parts.exponent(bh),b))
  finite_zero(za,zb,base,bias,ah,al,bh,bl,af,bf,{==},{==},nonzero)

def zero_flag(+base: Nat,+h: U32,+l: U32,proof: Operand.Finite<base,h,l>) -> {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}:
  Operand.Finite{zero,rank,exp,lo,hi} = proof
  zero

def finite_at(+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+af: {R.exponent_all(ah) == False{} : Bool},+bf: {R.exponent_all(bh) == False{} : Bool},
    +word: {L.pow2(32n) == base : Nat},nonzero: FiniteNonzero(base,bias,ah,al,bh,bl)) ->
    M.classes(F.Fin{},F.Fin{},ah,al,bh,bl,base,bias,F.add.both(F.F64{ah,al},F.F64{bh,bl},Parts.parts(F.Fin{},ah,al),Parts.parts(F.Fin{},bh,bl))):
  from_finite(base,bias,ah,al,bh,bl,af,bf,zero_flag(base,ah,al,Operand.exact(base,ah,al,word,af)),zero_flag(base,bh,bl,Operand.exact(base,bh,bl,word,bf)),nonzero)

def infinity_case(same: Bool,+s: U32) -> M.infinities(same,s,F.add.inf.both(same,s)):
  match same:
    case True{}: {==}
    case False{}: {==}

def selected(ca: F.Cls,cb: F.Cls,+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,word: {L.pow2(32n) == base : Nat},
    af: {R.class(ah,al) == ca : F.Cls},bf: {R.class(bh,bl) == cb : F.Cls},nonzero: FiniteNonzero(base,bias,ah,al,bh,bl)) ->
    M.classes(ca,cb,ah,al,bh,bl,base,bias,F.add.both(F.F64{ah,al},F.F64{bh,bl},Parts.parts(ca,ah,al),Parts.parts(cb,bh,bl))):
  match ca cb:
    case F.Nan{} F.Nan{}: {==}
    case F.Nan{} F.Inf{}: {==}
    case F.Nan{} F.Fin{}: {==}
    case F.Inf{} F.Nan{}: {==}
    case F.Fin{} F.Nan{}: {==}
    case F.Inf{} F.Inf{}: infinity_case(U32.is_eq(Bits.sign(ah),Bits.sign(bh)),Bits.sign(ah))
    case F.Inf{} F.Fin{}: {==}
    case F.Fin{} F.Inf{}: {==}
    case F.Fin{} F.Fin{}: finite_at(base,bias,ah,al,bh,bl,finite_flag(ah,al,af),finite_flag(bh,bl,bf),word,nonzero)

def exact(+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,word: {L.pow2(32n) == base : Nat},nonzero: FiniteNonzero(base,bias,ah,al,bh,bl)) ->
    M.Correct(base,bias,F.F64{ah,al},F.F64{bh,bl},F.F64.add(F.F64{ah,al},F.F64{bh,bl})):
  +ca = R.class(ah,al)
  +cb = R.class(bh,bl)
  +a : F.F64 = F.F64{ah,al}
  +b : F.F64 = F.F64{bh,bl}
  %Equal.sym(F.Parts,F.unpack(ah,al),Parts.parts(ca,ah,al),Parts.exact(ah,al)) : M.Correct(base,bias,a,b,F.add.both(a,b,_,F.unpack(bh,bl)))
  %Equal.sym(F.Parts,F.unpack(bh,bl),Parts.parts(cb,bh,bl),Parts.exact(bh,bl)) : M.Correct(base,bias,a,b,F.add.both(a,b,Parts.parts(ca,ah,al),_))
  selected(ca,cb,base,bias,ah,al,bh,bl,word,{==},{==},nonzero)

def negated(x: F.F64) -> {F.F64.neg(x) == M.flip_sign(x) : F.F64}:
  match x:
    case F.F64{h,l}: {==}

def subtraction(+base: Nat,+bias: Nat,+a: F.F64,+b: F.F64,proof: M.Correct(base,bias,a,M.flip_sign(b),F.F64.add(a,M.flip_sign(b)))) -> M.CorrectSub(base,bias,a,b,F.F64.sub(a,b)):
  %Equal.sym(F.F64,F.F64.neg(b),M.flip_sign(b),negated(b)) : M.Correct(base,bias,a,M.flip_sign(b),F.F64.add(a,_))
  proof
