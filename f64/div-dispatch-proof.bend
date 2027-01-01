import Base
import ./f64.bend as F
import ./div-round-model.bend as D
import ./mul-round-model.bend as M
import ./mul-unpack-proof.bend as P
import ./mul-dispatch-proof.bend as Dispatch
import ./mul-operand-proof.bend as Operand
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-repack-proof.bend as Bits

def sign(+a: U32,+b: U32) -> U32:
  U32.xor(Bits.sign(a),Bits.sign(b))

def Finite(+a: U32,+b: U32) -> Type:
  {M.exponent_all(a) == False{} : Bool} & {M.exponent_all(b) == False{} : Bool}

def Core(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat) -> Type:
  Finite(a,b) -> {Packed.zero(a,al) == False{} : Bool} -> {Packed.zero(b,bl) == False{} : Bool} ->
    M.rne_with(sign(a,b),C,T,z,o,radix,
      F.div.k(sign(a,b),P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl)))

def finite(za: Bool,zb: Bool,+a: U32,+al: U32,+b: U32,+bl: U32,
    +C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,+s: U32,+e: U32,+ma: F.W2,+f: U32,+mb: F.W2,
    nonzero: {Packed.zero(a,al) == False{} : Bool} -> {Packed.zero(b,bl) == False{} : Bool} ->
      M.rne_with(s,C,T,z,o,radix,F.div.k(s,e,ma,f,mb)),
    az: {Packed.zero(a,al) == za : Bool},bz: {Packed.zero(b,bl) == zb : Bool}) ->
    D.finite(za,zb,s,C,T,z,o,radix,F.div.fin.z(Bool.not(zb),Bool.not(za),s,e,ma,f,mb)):
  match za zb:
    case True{} True{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: nonzero(az,bz)

def flag_at(+h: U32,+l: U32,fp: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) ->
    {F.W2.nz(P.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}:
  Fields.FieldProof{_,_,select} = fp
  +e = Fields.exponent(h)
  Operand.zero_at(U32.is_lt(e,1),h,l,P.tiny(e),select)

def finite_step(+s: U32,+ea: U32,+ma: F.W2,+eb: U32,+mb: F.W2,+za: Bool,+zb: Bool,
    a: {F.W2.nz(ma) == Bool.not(za) : Bool},b: {F.W2.nz(mb) == Bool.not(zb) : Bool}) ->
    {F.div.fin.z(F.W2.nz(mb),F.W2.nz(ma),s,ea,ma,eb,mb) ==
      F.div.fin.z(Bool.not(zb),Bool.not(za),s,ea,ma,eb,mb) : F.F64}:
  +x = F.div.fin.z(F.W2.nz(mb),F.W2.nz(ma),s,ea,ma,eb,mb)
  +y = F.div.fin.z(F.W2.nz(mb),Bool.not(za),s,ea,ma,eb,mb)
  +z = F.div.fin.z(Bool.not(zb),Bool.not(za),s,ea,ma,eb,mb)
  Equal.trans(F.F64,x,y,z,
    Equal.cong(Bool,F.F64,k => F.div.fin.z(F.W2.nz(mb),k,s,ea,ma,eb,mb),F.W2.nz(ma),Bool.not(za),a),
    Equal.cong(Bool,F.F64,k => F.div.fin.z(k,Bool.not(za),s,ea,ma,eb,mb),F.W2.nz(mb),Bool.not(zb),b))

def finish_finite(+za: Bool,+zb: Bool,+s: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,+x: F.F64,+y: F.F64,step: {x == y : F.F64},
    proof: D.finite(za,zb,s,C,T,z,o,radix,y)) -> D.finite(za,zb,s,C,T,z,o,radix,x):
  %Equal.sym(F.F64,x,y,step) : D.finite(za,zb,s,C,T,z,o,radix,_)
  proof

def finite_parts(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,
    +af: {M.exponent_all(a) == False{} : Bool},+bf: {M.exponent_all(b) == False{} : Bool},core: Core(a,al,b,bl,C,T,z,o,radix)) ->
    D.classify(F.Fin{},F.Fin{},a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(P.parts(F.Fin{},a,al),P.parts(F.Fin{},b,bl))):
  +za = Packed.zero(a,al)
  +zb = Packed.zero(b,bl)
  +ma = P.mantissa(a,al)
  +mb = P.mantissa(b,bl)
  +s = sign(a,b)
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +x = F.div.parts(P.parts(F.Fin{},a,al),P.parts(F.Fin{},b,bl))
  +y = F.div.fin.z(Bool.not(zb),Bool.not(za),s,ea,ma,eb,mb)
  +za_proof = flag_at(a,al,Fields.exact(a,af))
  +zb_proof = flag_at(b,bl,Fields.exact(b,bf))
  +step = finite_step(s,ea,ma,eb,mb,za,zb,za_proof,zb_proof)
  selected = finite(za,zb,a,al,b,bl,C,T,z,o,radix,s,ea,ma,eb,mb,core((af,bf)),{==},{==})
  finish_finite(za,zb,s,C,T,z,o,radix,x,y,step,selected)

def cases(ca: F.Cls,cb: F.Cls,+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,
    left: {M.class(a,al) == ca : F.Cls},right: {M.class(b,bl) == cb : F.Cls},core: Core(a,al,b,bl,C,T,z,o,radix)) ->
    D.classify(ca,cb,a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(P.parts(ca,a,al),P.parts(cb,b,bl))):
  match ca cb:
    case F.Nan{} F.Nan{}: {==}
    case F.Nan{} F.Inf{}: {==}
    case F.Nan{} F.Fin{}: {==}
    case F.Inf{} F.Nan{}: {==}
    case F.Inf{} F.Inf{}: {==}
    case F.Inf{} F.Fin{}: {==}
    case F.Fin{} F.Nan{}: {==}
    case F.Fin{} F.Inf{}: {==}
    case F.Fin{} F.Fin{}: finite_parts(a,al,b,bl,C,T,z,o,radix,Dispatch.finite_flag(a,al,left),Dispatch.finite_flag(b,bl,right),core)

def retarget(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,+ca: F.Cls,+cb: F.Cls,+pa: F.Parts,+pb: F.Parts,+qa: F.Parts,+qb: F.Parts,
    left: {qa == pa : F.Parts},right: {qb == pb : F.Parts},
    proof: D.classify(ca,cb,a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(qa,qb))) ->
    D.classify(ca,cb,a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(pa,pb)):
  %left : D.classify(ca,cb,a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(_,pb))
  %right : D.classify(ca,cb,a,al,b,bl,sign(a,b),C,T,z,o,radix,F.div.parts(qa,_))
  proof

def exact(+a: U32,+al: U32,+b: U32,+bl: U32,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,core: Core(a,al,b,bl,C,T,z,o,radix)) ->
    D.classify(M.class(a,al),M.class(b,bl),a,al,b,bl,sign(a,b),C,T,z,o,radix,F.F64.div(F.F64{a,al},F.F64{b,bl})):
  +ca = M.class(a,al)
  +cb = M.class(b,bl)
  +pa = F.unpack(a,al)
  +pb = F.unpack(b,bl)
  +qa = P.parts(ca,a,al)
  +qb = P.parts(cb,b,bl)
  retarget(a,al,b,bl,C,T,z,o,radix,ca,cb,pa,pb,qa,qb,Equal.sym(F.Parts,pa,qa,P.exact(a,al)),Equal.sym(F.Parts,pb,qb,P.exact(b,bl)),
    cases(ca,cb,a,al,b,bl,C,T,z,o,radix,{==},{==},core))
