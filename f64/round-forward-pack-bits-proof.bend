import Base
import ./f64.bend as F
import ./round-pack-fields-proof.bend as Pack
import ./round-unit-add-proof.bend as U
import ./round-significand-proof.bend as Sig
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-reader-repack-proof.bend as Repack
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def signed_weight(s: Bool,+p: Nat) -> {Nat.mul(U32.to_nat(F.u01(s)),p) == L.scale(s,p) : Nat}:
  match s:
    case False{}: {==}
    case True{}: N.one_mul(p)

def integer(+s: Bool,+p: Nat,+e: Nat,+n: Nat,
    prefix: {n == Nat.add(L.scale(s,p),e) : Nat}) -> {Nat.add(Nat.mul(U32.to_nat(F.u01(s)),p),e) == n : Nat}:
  +w = U32.to_nat(F.u01(s))
  Equal.trans(Nat,Nat.add(Nat.mul(w,p),e),Nat.add(L.scale(s,p),e),n,
    Equal.cong(Nat,Nat,t => Nat.add(t,e),Nat.mul(w,p),L.scale(s,p),signed_weight(s,p)),Equal.sym(Nat,n,Nat.add(L.scale(s,p),e),prefix))

def sign_rank(+s: Bool,+h: U32,+e: Nat,+v: U32,+p: Nat,
    width: {L.pow2(11n) == p : Nat},pref: {U32.to_nat(v) == Nat.add(L.scale(s,p),e) : Nat},
    select: {U32.shrn(v,11n) == Repack.sign(h) : U32},
    +fit: N.lt(e,p),pos: N.lt(0n,p)) -> {Repack.sign(h) == F.u01(s) : U32}:
  +n = U32.to_nat(v)
  +k = U32.to_nat(F.u01(s))
  +q = U32.shrn(v,11n)
  +r = Repack.sign(h)
  +rank = L.div_unique(p,k,e,n,pos,fit,integer(s,p,e,n,pref))
  +exact = Equal.trans(Nat,U32.to_nat(r),U32.to_nat(q),Nat.div(n,L.pow2(11n)),
    Equal.cong(U32,Nat,U32.to_nat,r,q,Equal.sym(U32,q,r,select)),Field.shrn_nat(v,11n))
  L.u32_to_nat_inj(r,F.u01(s),Equal.trans(Nat,U32.to_nat(r),Nat.div(n,L.pow2(11n)),k,exact,
    (%Equal.sym(Nat,L.pow2(11n),p,width) : {Nat.div(n,_) == k : Nat}; Equal.sym(Nat,k,Nat.div(n,p),rank))))

def exp_rank(+s: Bool,+e: U32,+h: U32,+p: Nat,
    width: {L.pow2(11n) == p : Nat},pref: {U32.to_nat(U32.shrn(h,20n)) == Nat.add(L.scale(s,p),U32.to_nat(e)) : Nat},
    fit: N.lt(U32.to_nat(e),p)) -> {Fields.exponent(h) == e : U32}:
  +v = U32.shrn(h,20n)
  +r = U32.to_nat(e)
  +n = U32.to_nat(v)
  +k = U32.to_nat(F.u01(s))
  +b = L.pow2(11n)
  +rank = L.mod_unique(k,r,n,p,fit,integer(s,p,r,n,pref))
  L.u32_to_nat_inj(Fields.exponent(h),e,Equal.trans(Nat,U32.to_nat(Fields.exponent(h)),Nat.mod(n,b),r,Field.mask_mod(v,11,{==}),
    (%Equal.sym(Nat,b,p,width) : {Nat.mod(n,_) == r : Nat}; Equal.sym(Nat,r,Nat.mod(n,p),rank))))

type PackedBits<-s: Bool,-e: U32,-a: U32,-b: U32> is Data:
  PackedBits{sign: {Repack.sign(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == F.u01(s) : U32},
    exp: {Fields.exponent(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == e : U32},
    frac: {Sig.fraction(F.F64.hi(F.F64.pack(F.u01(s),e,a,b))) == Sig.fraction(a) : U32}}

def at(+s: Bool,+e: U32,+a: U32,+b: U32,+p: Nat,
    +width: {L.pow2(11n) == p : Nat},+fit: N.lt(U32.to_nat(e),p),pos: N.lt(0n,p),
    +head: {U32.to_nat(U32.shrn(F.F64.hi(F.F64.pack(F.u01(s),e,a,b)),20n)) == Nat.add(L.scale(s,p),U32.to_nat(e)) : Nat}) -> PackedBits<s,e,a,b>:
  +h = F.F64.hi(F.F64.pack(F.u01(s),e,a,b))
  +v = U32.shrn(h,20n)
  PackedBits{sign_rank(s,h,U32.to_nat(e),v,p,width,head,Repack.shift_compose(h,11n,20n),fit,pos),exp_rank(s,e,h,p,width,head,fit),Pack.fraction(F.u01(s),e,a,b)}

def exact(+s: Bool,+e: U32,+a: U32,+b: U32,+fit: N.lt(U32.to_nat(e),L.pow2(11n))) -> PackedBits<s,e,a,b>:
  at(s,e,a,b,L.pow2(11n),{==},fit,Field.pow2_pos(11n),Pack.exp_head(s,e,a,b,fit))

def normal_sig(+h: U32,+a: U32,frac: {Sig.fraction(h) == Sig.fraction(a) : U32},
    lo: N.le(L.pow2(20n),U32.to_nat(a)),hi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n)))) -> {U.sig_word(h) == a : U32}:
  +f = U32.to_nat(Sig.fraction(a))
  +b = L.pow2(20n)
  +q = U.sig_word(h)
  +x = U32.to_nat(a)
  L.u32_to_nat_inj(q,a,Equal.trans(Nat,U32.to_nat(q),Nat.add(b,U32.to_nat(Sig.fraction(h))),x,Sig.sig_value(h),
    Equal.trans(Nat,Nat.add(b,U32.to_nat(Sig.fraction(h))),Nat.add(b,f),x,
      Equal.cong(U32,Nat,t => Nat.add(b,U32.to_nat(t)),Sig.fraction(h),Sig.fraction(a),frac),
      Equal.sym(Nat,x,Nat.add(b,f),Sig.normal_frac(a,lo,hi)))))
