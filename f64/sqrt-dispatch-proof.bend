import Base
import ./f64.bend as F
import ./sqrt-round-model.bend as Model
import ./mul-round-model.bend as Packed
import ./mul-unpack-proof.bend as Parts
import ./mul-dispatch-proof.bend as Class
import ./decimal-printer-packed-proof.bend as Bits
import ./decimal-reader-repack-proof.bend as Sign
import bend-mathlib@0.8.0.0/bool.bend as B

def norm(+h: U32,+l: U32) -> F.F64:
  F.sqrt.norm(Parts.exponent(h),Parts.mantissa(h,l),U32.sub(52,F.W2.msb(Parts.mantissa(h,l))))

def Core(+base: Nat,+bias: Nat,+h: U32,+l: U32) -> Type:
  {Packed.exponent_all(h) == False{} : Bool} -> {Bits.zero(h,l) == False{} : Bool} -> Model.Positive(base,Model.coordinate(base,bias,h,l),norm(h,l))

def chosen(z: Bool,pos: Bool,+h: U32,+l: U32) -> F.F64:
  match z pos:
    case True{} _: F.F64.zero.sign(Sign.sign(h))
    case False{} False{}: F.F64.nan()
    case False{} True{}: norm(h,l)

def native(z: Bool,pos: Bool,+h: U32,+l: U32,p: {U32.is_zero(Sign.sign(h)) == pos : Bool}) ->
    {F.sqrt.zero(Bool.not(z),Sign.sign(h),Parts.exponent(h),Parts.mantissa(h,l)) == chosen(z,pos,h,l) : F.F64}:
  match z pos:
    case True{} _: {==}
    case False{} False{}:
      %Equal.sym(Bool,U32.is_zero(Sign.sign(h)),False{},p) : {F.sqrt.sign(_,Parts.exponent(h),Parts.mantissa(h,l)) == F.F64.nan() : F.F64}
      {==}
    case False{} True{}:
      %Equal.sym(Bool,U32.is_zero(Sign.sign(h)),True{},p) : {F.sqrt.sign(_,Parts.exponent(h),Parts.mantissa(h,l)) == norm(h,l) : F.F64}
      {==}

def selected(z: Bool,pos: Bool,+base: Nat,+bias: Nat,+h: U32,+l: U32,+fin: {Packed.exponent_all(h) == False{} : Bool},
    ez: {Bits.zero(h,l) == z : Bool},core: Core(base,bias,h,l)) -> Model.finite(z,pos,base,bias,h,l,chosen(z,pos,h,l)):
  match z pos:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: core(fin,ez)

def finite_route(+h: U32,+l: U32,fin: {Packed.exponent_all(h) == False{} : Bool}) ->
    {F.sqrt.parts(Parts.parts(F.Fin{},h,l)) == chosen(Bits.zero(h,l),U32.is_zero(Sign.sign(h)),h,l) : F.F64}:
  +sg = Sign.sign(h)
  +w = Parts.mantissa(h,l)
  +e = Parts.exponent(h)
  +nz = F.W2.nz(w)
  +bz = Bits.zero(h,l)
  +flag = Equal.trans(Bool,nz,Bool.not(Bool.not(nz)),Bool.not(bz),Equal.sym(Bool,Bool.not(Bool.not(nz)),nz,B.not_not(nz)),
    Equal.cong(Bool,Bool,Bool.not,Bool.not(nz),bz,Class.zero_flag(h,l,fin)))
  +first = F.sqrt.zero(nz,sg,e,w)
  +next = F.sqrt.zero(Bool.not(bz),sg,e,w)
  Equal.trans(F.F64,first,next,chosen(bz,U32.is_zero(sg),h,l),Equal.cong(Bool,F.F64,b => F.sqrt.zero(b,sg,e,w),nz,Bool.not(bz),flag),
    native(bz,U32.is_zero(sg),h,l,{==}))

def finite_at(+base: Nat,+bias: Nat,+h: U32,+l: U32,+a: F.F64,+b: F.F64,eq: {a == b : F.F64},
    proof: Model.by_class(F.Fin{},base,bias,h,l,b)) -> Model.by_class(F.Fin{},base,bias,h,l,a):
  %Equal.sym(F.F64,a,b,eq) : Model.by_class(F.Fin{},base,bias,h,l,_)
  proof

def infinity(pos: Bool) -> Model.infinity(pos,F.sqrt.inf(pos)):
  match pos:
    case False{}: {==}
    case True{}: {==}

def classified(c: F.Cls,+base: Nat,+bias: Nat,+h: U32,+l: U32,eq: {Packed.class(h,l) == c : F.Cls},core: Core(base,bias,h,l)) ->
    Model.by_class(c,base,bias,h,l,F.sqrt.parts(Parts.parts(c,h,l))):
  match c:
    case F.Nan{}: {==}
    case F.Inf{}: infinity(U32.is_zero(Sign.sign(h)))
    case F.Fin{}:
      +fin = Class.finite_flag(h,l,eq)
      +z = Bits.zero(h,l)
      +pos = U32.is_zero(Sign.sign(h))
      finite_at(base,bias,h,l,F.sqrt.parts(Parts.parts(F.Fin{},h,l)),chosen(z,pos,h,l),finite_route(h,l,fin),selected(z,pos,base,bias,h,l,fin,{==},core))

def at(+base: Nat,+bias: Nat,+h: U32,+l: U32,+native: F.F64,+modeled: F.F64,e: {native == modeled : F.F64},
    proof: Model.by_class(Packed.class(h,l),base,bias,h,l,modeled)) -> Model.Correct_at(base,bias,F.F64{h,l},native):
  %Equal.sym(F.F64,native,modeled,e) : Model.Correct_at(base,bias,F.F64{h,l},_)
  proof

def exact(+base: Nat,+bias: Nat,+h: U32,+l: U32,core: Core(base,bias,h,l)) -> Model.Correct_at(base,bias,F.F64{h,l},F.F64.sqrt(F.F64{h,l})):
  +c = Packed.class(h,l)
  +model = Parts.parts(c,h,l)
  +lhs = F.F64.sqrt(F.F64{h,l})
  +out = F.sqrt.parts(model)
  +eq = Equal.cong(F.Parts,F.F64,k => F.sqrt.parts(k),F.unpack(h,l),model,Parts.exact(h,l))
  at(base,bias,h,l,lhs,out,eq,classified(c,base,bias,h,l,{==},core))
