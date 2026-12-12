import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-unpack-proof.bend as P
import ./mul-operand-proof.bend as Operand
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-repack-proof.bend as Bits
import ./trunc-proof.bend as Trunc
import bend-mathlib@0.8.0.0/bool.bend as B

def sign(+a: U32,+b: U32) -> U32: U32.xor(Bits.sign(a),Bits.sign(b))

def zero_flag_at(+h: U32,+l: U32,v: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) ->
    {Bool.not(F.W2.nz(P.mantissa(h,l))) == Packed.zero(h,l) : Bool}:
  Fields.FieldProof{_,_,rank} = v
  +e = Fields.exponent(h)
  +eq = Operand.zero_at(U32.is_lt(e,1),h,l,P.tiny(e),rank)
  Equal.trans(Bool,Bool.not(F.W2.nz(P.mantissa(h,l))),Bool.not(Bool.not(Packed.zero(h,l))),Packed.zero(h,l),
    Equal.cong(Bool,Bool,Bool.not,F.W2.nz(P.mantissa(h,l)),Bool.not(Packed.zero(h,l)),eq),B.not_not(Packed.zero(h,l)))

def zero_flag(+h: U32,+l: U32,finite: {M.exponent_all(h) == False{} : Bool}) ->
    {Bool.not(F.W2.nz(P.mantissa(h,l))) == Packed.zero(h,l) : Bool}:
  zero_flag_at(h,l,Fields.exact(h,finite))

def not_finite(all: Bool,z: Bool,t: {F.Cls.fin(M.class_at(all,z)) == True{} : Bool}) -> {all == False{} : Bool}:
  match all z:
    case False{} _: {==}
    case True{} True{}: Empty.absurd({True{} == False{} : Bool},Trunc.false_true(t))
    case True{} False{}: Empty.absurd({True{} == False{} : Bool},Trunc.false_true(t))

def finite_flag(+h: U32,+l: U32,e: {M.class(h,l) == F.Fin{} : F.Cls}) -> {M.exponent_all(h) == False{} : Bool}:
  not_finite(M.exponent_all(h),M.empty_fraction(h,l),Equal.cong(F.Cls,Bool,F.Cls.fin,M.class(h,l),F.Fin{},e))

def significands(+a: U32,+al: U32,+b: U32,+bl: U32) -> F.F64:
  F.mul.sig(Bits.sign(a),P.exponent(a),P.mantissa(a,al),Bits.sign(b),P.exponent(b),P.mantissa(b,bl))

def Core(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat) -> Type:
  {M.exponent_all(a) == False{} : Bool} -> {M.exponent_all(b) == False{} : Bool} ->
  {Packed.zero(a,al) == False{} : Bool} -> {Packed.zero(b,bl) == False{} : Bool} ->
  M.rne_with(sign(a,b),C,D,Z,O,R,significands(a,al,b,bl))

def chosen(az: Bool,bz: Bool,s: U32,out: F.F64) -> F.F64:
  match az bz:
    case True{} _: F.F64.zero.sign(s)
    case False{} True{}: F.F64.zero.sign(s)
    case False{} False{}: out

def selected_at(az: Bool,bz: Bool,+s: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,+out: F.F64,
    proof: {az == False{} : Bool} -> {bz == False{} : Bool} -> M.rne_with(s,C,D,Z,O,R,out)) ->
    M.finite_result(az,bz,s,C,D,Z,O,R,chosen(az,bz,s,out)):
  match az bz:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: proof({==},{==})

def choose_native(az: Bool,bz: Bool,+s: U32,+sa: U32,+ea: U32,+ma: F.W2,+sb: U32,+eb: U32,+mb: F.W2) ->
    {F.mul.z(az,bz,s,sa,ea,ma,sb,eb,mb) == chosen(az,bz,s,F.mul.sig(sa,ea,ma,sb,eb,mb)) : F.F64}:
  match az bz:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def finite_step(+a: U32,+al: U32,+b: U32,+bl: U32,az: {M.exponent_all(a) == False{} : Bool},bz: {M.exponent_all(b) == False{} : Bool}) ->
    {F.mul.parts(P.parts(F.Fin{},a,al),P.parts(F.Fin{},b,bl)) ==
      F.mul.z(Packed.zero(a,al),Packed.zero(b,bl),sign(a,b),Bits.sign(a),P.exponent(a),P.mantissa(a,al),Bits.sign(b),P.exponent(b),P.mantissa(b,bl)) : F.F64}:
  +sa = Bits.sign(a)
  +sb = Bits.sign(b)
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +ma = P.mantissa(a,al)
  +mb = P.mantissa(b,bl)
  +s = sign(a,b)
  +za = Bool.not(F.W2.nz(ma))
  +zb = Bool.not(F.W2.nz(mb))
  +x = Packed.zero(a,al)
  +y = Packed.zero(b,bl)
  +u = F.mul.z(za,zb,s,sa,ea,ma,sb,eb,mb)
  +v = F.mul.z(x,zb,s,sa,ea,ma,sb,eb,mb)
  +w = F.mul.z(x,y,s,sa,ea,ma,sb,eb,mb)
  Equal.trans(F.F64,u,v,w,Equal.cong(Bool,F.F64,k => F.mul.z(k,zb,s,sa,ea,ma,sb,eb,mb),za,x,zero_flag(a,al,az)),
    Equal.cong(Bool,F.F64,k => F.mul.z(x,k,s,sa,ea,ma,sb,eb,mb),zb,y,zero_flag(b,bl,bz)))

def finish_finite(+a: U32,+al: U32,+b: U32,+bl: U32,+s: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,+x: F.F64,+y: F.F64,r: {x == y : F.F64},
    proof: M.finite_result(Packed.zero(a,al),Packed.zero(b,bl),s,C,D,Z,O,R,y)) ->
    M.finite_result(Packed.zero(a,al),Packed.zero(b,bl),s,C,D,Z,O,R,x):
  %Equal.sym(F.F64,x,y,r) : M.finite_result(Packed.zero(a,al),Packed.zero(b,bl),s,C,D,Z,O,R,_)
  proof

def finite_selected(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,af: {M.exponent_all(a) == False{} : Bool},bf: {M.exponent_all(b) == False{} : Bool},proof: Core(a,al,b,bl,C,D,Z,O,R)) ->
    M.finite_result(Packed.zero(a,al),Packed.zero(b,bl),sign(a,b),C,D,Z,O,R,F.mul.z(Packed.zero(a,al),Packed.zero(b,bl),sign(a,b),Bits.sign(a),P.exponent(a),P.mantissa(a,al),Bits.sign(b),P.exponent(b),P.mantissa(b,bl))):
  +z = Packed.zero(a,al)
  +w = Packed.zero(b,bl)
  +s = sign(a,b)
  +sa = Bits.sign(a)
  +sb = Bits.sign(b)
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +ma = P.mantissa(a,al)
  +mb = P.mantissa(b,bl)
  +out = F.mul.sig(sa,ea,ma,sb,eb,mb)
  finish_finite(a,al,b,bl,s,C,D,Z,O,R,F.mul.z(z,w,s,sa,ea,ma,sb,eb,mb),chosen(z,w,s,out),choose_native(z,w,s,sa,ea,ma,sb,eb,mb),
    selected_at(z,w,s,C,D,Z,O,R,out,proof(af,bf)))

def finite(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,+af: {M.exponent_all(a) == False{} : Bool},+bf: {M.exponent_all(b) == False{} : Bool},proof: Core(a,al,b,bl,C,D,Z,O,R)) ->
    M.by_class_with(F.Fin{},F.Fin{},a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(P.parts(F.Fin{},a,al),P.parts(F.Fin{},b,bl))):
  +s = sign(a,b)
  +z = Packed.zero(a,al)
  +w = Packed.zero(b,bl)
  +sa = Bits.sign(a)
  +sb = Bits.sign(b)
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +ma = P.mantissa(a,al)
  +mb = P.mantissa(b,bl)
  finish_finite(a,al,b,bl,s,C,D,Z,O,R,F.mul.parts(P.parts(F.Fin{},a,al),P.parts(F.Fin{},b,bl)),F.mul.z(z,w,s,sa,ea,ma,sb,eb,mb),
    finite_step(a,al,b,bl,af,bf),finite_selected(a,al,b,bl,C,D,Z,O,R,af,bf,proof))

def infinite(z: Bool,+s: U32) -> M.infinite_at(z,s,F.mul.inf.z(z,s)):
  match z:
    case False{}: {==}
    case True{}: {==}

def left_infinite(z: Bool,+s: U32) -> M.infinite_at(z,s,F.mul.inf.z(Bool.or(z,False{}),s)):
  match z:
    case False{}: {==}
    case True{}: {==}

def cases(ca: F.Cls,cb: F.Cls,+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,
    left: {M.class(a,al) == ca : F.Cls},right: {M.class(b,bl) == cb : F.Cls},proof: Core(a,al,b,bl,C,D,Z,O,R)) ->
    M.by_class_with(ca,cb,a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(P.parts(ca,a,al),P.parts(cb,b,bl))):
  match ca cb:
    case F.Nan{} F.Nan{}: {==}
    case F.Nan{} F.Inf{}: {==}
    case F.Nan{} F.Fin{}: {==}
    case F.Inf{} F.Nan{}: {==}
    case F.Fin{} F.Nan{}: {==}
    case F.Inf{} F.Inf{}: {==}
    case F.Inf{} F.Fin{}:
      %Equal.sym(Bool,Bool.not(F.W2.nz(P.mantissa(b,bl))),Packed.zero(b,bl),zero_flag(b,bl,finite_flag(b,bl,right))) :
        M.infinite_at(Packed.zero(b,bl),sign(a,b),F.mul.inf.z(_,sign(a,b)))
      infinite(Packed.zero(b,bl),sign(a,b))
    case F.Fin{} F.Inf{}:
      %Equal.sym(Bool,Bool.not(F.W2.nz(P.mantissa(a,al))),Packed.zero(a,al),zero_flag(a,al,finite_flag(a,al,left))) :
        M.infinite_at(Packed.zero(a,al),sign(a,b),F.mul.inf.z(Bool.or(_,False{}),sign(a,b)))
      left_infinite(Packed.zero(a,al),sign(a,b))
    case F.Fin{} F.Fin{}: finite(a,al,b,bl,C,D,Z,O,R,finite_flag(a,al,left),finite_flag(b,bl,right),proof)

def retarget(+ac: F.Cls,+bc: F.Cls,+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,+pa: F.Parts,+pb: F.Parts,+qa: F.Parts,+qb: F.Parts,
    left: {qa == pa : F.Parts},right: {qb == pb : F.Parts},
    proof: M.by_class_with(ac,bc,a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(qa,qb))) ->
    M.by_class_with(ac,bc,a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(pa,pb)):
  %left : M.by_class_with(ac,bc,a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(_,pb))
  %right : M.by_class_with(ac,bc,a,al,b,bl,sign(a,b),C,D,Z,O,R,F.mul.parts(qa,_))
  proof

def with_ratio(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+D: Nat,+Z: Nat,+O: Nat,+R: Nat,proof: Core(a,al,b,bl,C,D,Z,O,R)) ->
    M.by_class_with(M.class(a,al),M.class(b,bl),a,al,b,bl,sign(a,b),C,D,Z,O,R,F.F64.mul(F.F64{a,al},F.F64{b,bl})):
  +ac = M.class(a,al)
  +bc = M.class(b,bl)
  +pa = F.unpack(a,al)
  +pb = F.unpack(b,bl)
  +qa = P.parts(ac,a,al)
  +qb = P.parts(bc,b,bl)
  retarget(ac,bc,a,al,b,bl,C,D,Z,O,R,pa,pb,qa,qb,Equal.sym(F.Parts,pa,qa,P.exact(a,al)),Equal.sym(F.Parts,pb,qb,P.exact(b,bl)),
    cases(ac,bc,a,al,b,bl,C,D,Z,O,R,{==},{==},proof))
