import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-operand-proof.bend as Operand
import ./round-forward-pack-route-proof.bend as Route
import ./round-forward-pack-flags-proof.bend as Flags
import ./round-forward-pack-bits-proof.bend as Bits
import ./round-forward-emitted-fields-proof.bend as Decode
import ./round-forward-output-window-proof.bend as Output
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-repack-proof.bend as Sign
import ./decimal-pack-proof.bend as Pack
import ./round-significand-proof.bend as Sig
import ./round-unit-add-proof.bend as U
import ./round-increment-proof.bend as Inc
import ./sqrt-midpoint-proof.bend as Mid
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def eq_plus(+base: Nat,+r: Nat) -> {Nat.is_eq(Nat.add(base,r),base) == Nat.is_eq(r,0n) : Bool}:
  match base:
    case 0n: {==}
    case 1n+p: eq_plus(p,r)

def balance_at(+base: Nat,+sig: Nat,+frac: Nat,+hidden: Nat,+b: Nat,+m: Nat,+lo: Nat,
    sig_eq: {sig == Nat.add(hidden,frac) : Nat},rank: {Nat.add(Nat.mul(sig,base),b) == m : Nat},
    edge: {Nat.mul(hidden,base) == lo : Nat}) ->
    {m == Nat.add(lo,Nat.add(Nat.mul(frac,base),b)) : Nat}:
  +hi = Nat.mul(hidden,base)
  +r = Nat.mul(frac,base)
  %rank : {_ == Nat.add(lo,Nat.add(r,b)) : Nat}
  %edge : {Nat.add(Nat.mul(sig,base),b) == Nat.add(_,Nat.add(r,b)) : Nat}
  %Equal.sym(Nat,sig,Nat.add(hidden,frac),sig_eq) : {Nat.add(Nat.mul(_,base),b) == Nat.add(hi,Nat.add(r,b)) : Nat}
  %Equal.sym(Nat,Nat.mul(Nat.add(hidden,frac),base),Nat.add(hi,r),N.add_mul(hidden,frac,base)) : {Nat.add(_,b) == Nat.add(hi,Nat.add(r,b)) : Nat}
  N.add_assoc(hi,r,b)

def coeff_balance(+base: Nat,+h: U32,+b: U32,+m: Nat,+lo: Nat,
    rank: {Inc.decode(base,F.W2{U.sig_word(h),b}) == m : Nat},hidden: {Nat.mul(L.pow2(20n),base) == lo : Nat}) ->
    {m == Nat.add(lo,Inc.decode(base,F.W2{Sig.fraction(h),b})) : Nat}:
  balance_at(base,U32.to_nat(U.sig_word(h)),U32.to_nat(Sig.fraction(h)),L.pow2(20n),U32.to_nat(b),m,lo,Sig.sig_value(h),rank,hidden)

def empty_fraction(+base: Nat,+h: U32,+b: U32,+m: Nat,+lo: Nat,pos: N.lt(0n,base),
    balance: {m == Nat.add(lo,Inc.decode(base,F.W2{Sig.fraction(h),b})) : Nat}) -> {M.empty_fraction(h,b) == Nat.is_eq(m,lo) : Bool}:
  +t = Inc.decode(base,F.W2{Sig.fraction(h),b})
  +p = Nat.is_eq(t,0n)
  %Equal.sym(Nat,m,Nat.add(lo,t),balance) : {M.empty_fraction(h,b) == Nat.is_eq(_,lo) : Bool}
  Equal.trans(Bool,M.empty_fraction(h,b),p,Nat.is_eq(Nat.add(lo,t),lo),Pack.zero_rank(Sig.fraction(h),b,base,pos),
    Equal.sym(Bool,Nat.is_eq(Nat.add(lo,t),lo),p,eq_plus(lo,t)))

type Normal<-base: Nat,-out: F.F64,-be: Nat,-m: Nat,-lo: Nat> is Data:
  Normal{+h: U32,+l: U32,bits: {out == F.F64{h,l} : F.F64},sign: {Sign.sign(h) == 0 : U32},
    exp: {U32.to_nat(Fields.biased(h)) == be : Nat},above: N.lt(1n,be),finite: {M.exponent_all(h) == False{} : Bool},
    coeff: {M.mantissa(base,h,l) == m : Nat},even: {Packed.parity(l) == Mid.even(m) : Bool},empty: {M.empty_fraction(h,l) == Nat.is_eq(m,lo) : Bool}}

def low_ok(+a: U32,+b: U32,nonzero: {U32.is_zero(a) == False{} : Bool}) -> {Bool.and(U32.is_zero(a),U32.is_zero(b)) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_zero(a),False{},nonzero) : {Bool.and(_,U32.is_zero(b)) == False{} : Bool}
  {==}

def from_decode(+base: Nat,+half: Nat,+e: U32,+a: U32,+b: U32,+be: Nat,+m: Nat,+lo: Nat,+radix: {Nat.double(half) == base : Nat},
    pos: N.lt(0n,base),ex: {U32.to_nat(U32.sub(e,4096)) == be : Nat},above: N.lt(1n,be),
    alo: N.le(L.pow2(20n),U32.to_nat(a)),ahi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n))),
    +rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},hidden: {Nat.mul(L.pow2(20n),base) == lo : Nat},
    emit: {F.round.pack(0,e,a,b) == F.F64{F.F64.hi(F.F64.pack(0,U32.sub(e,4096),a,b)),b} : F.F64},
    bits: Bits.PackedBits<False{},U32.sub(e,4096),a,b>,decode: Decode.Decoded<base,False{},U32.sub(e,4096),a,b,U32.sub(e,4096)>) ->
    Normal<base,F.round.pack(0,e,a,b),be,m,lo>:
  Bits.PackedBits{_,_,frac} = bits
  Decode.Decoded{sgn,finite,_,biased,coefficient} = decode
  +h = F.F64.hi(F.F64.pack(0,U32.sub(e,4096),a,b))
  +e_rank = Equal.trans(Nat,U32.to_nat(Fields.biased(h)),U32.to_nat(U32.sub(e,4096)),be,
    Equal.cong(U32,Nat,U32.to_nat,Fields.biased(h),U32.sub(e,4096),biased),ex)
  +m_rank = Equal.trans(Nat,M.mantissa(base,h,b),Inc.decode(base,F.W2{a,b}),m,
    Equal.cong(U32,Nat,k => Inc.decode(base,F.W2{k,b}),Fields.high(h),a,coefficient),rank)
  +sig = Bits.normal_sig(h,a,frac,alo,ahi)
  +sig_rank = Equal.trans(Nat,Inc.decode(base,F.W2{U.sig_word(h),b}),Inc.decode(base,F.W2{a,b}),m,
    Equal.cong(U32,Nat,k => Inc.decode(base,F.W2{k,b}),U.sig_word(h),a,sig),rank)
  +par : {Packed.parity(b) == Mid.even(m) : Bool} =
    (%rank : {Packed.parity(b) == Mid.even(_) : Bool}; Output.parity(base,half,a,b,radix))
  Normal{h,b,emit,sgn,e_rank,above,finite,m_rank,par,empty_fraction(base,h,b,m,lo,pos,coeff_balance(base,h,b,m,lo,sig_rank,hidden))}

def emitted(+base: Nat,+half: Nat,+e: U32,+a: U32,+b: U32,+be: Nat,+m: Nat,+lo: Nat,+radix: {Nat.double(half) == base : Nat},
    +pos: N.lt(0n,base),+ex: {U32.to_nat(U32.sub(e,4096)) == be : Nat},above: N.lt(1n,be),
    +fit: N.lt(U32.to_nat(U32.sub(e,4096)),U32.to_nat(2047)),+p: N.lt(0n,U32.to_nat(U32.sub(e,4096))),
    +alo: N.le(L.pow2(20n),U32.to_nat(a)),+ahi: N.lt(U32.to_nat(a),Nat.double(L.pow2(20n))),
    +wide: {U32.is_lt(a,1048576) == False{} : Bool},+rank: {Inc.decode(base,F.W2{a,b}) == m : Nat},hidden: {Nat.mul(L.pow2(20n),base) == lo : Nat},
    +bits: Bits.PackedBits<False{},U32.sub(e,4096),a,b>) -> Normal<base,F.round.pack(0,e,a,b),be,m,lo>:
  +u = U32.sub(e,4096)
  +h = F.F64.hi(F.F64.pack(0,u,a,b))
  +nz = low_ok(a,b,Operand.word_nz(a,N.lt_of_lt_of_le(0n,L.pow2(20n),U32.to_nat(a),Field.pow2_pos(20n),alo)))
  +not_inf = Flags.over_flag(u,2047,U32.to_nat(u),U32.to_nat(2047),True{},{==},{==},fit)
  +emit : {F.round.pack(0,e,a,b) == F.F64{h,b} : F.F64} = Route.select(0,e,a,b,False{},False{},False{},not_inf,nz,wide)
  from_decode(base,half,e,a,b,be,m,lo,radix,pos,ex,above,alo,ahi,rank,hidden,emit,bits,Decode.from_normal(base,False{},u,a,b,p,fit,alo,ahi,bits))

