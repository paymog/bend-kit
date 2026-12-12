import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-mantissa-proof.bend as Mantissa
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-printer-shifts-proof.bend as Shifts
import ./decimal-printer-normalized-proof.bend as Print
import ./decimal-reader-seed-proof.bend as Seed
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-print-scale-proof.bend as Sc
import ./decimal-reader-cell-proof.bend as Cell
import ./decimal-reader-round-cell-proof.bend as Replay
import ./decimal-reader-binade-exponent-proof.bend as Exp
import ./decimal-fast-rational-ledger-proof.bend as Algebra
import ./decimal-estimate-balance-proof.bend as Sums
import ./decimal-limb-proof.bend as Big
import ./decimal-order-proof.bend as Canon
import ./decimal-cache-product-interval-proof.bend as Cast
import ./round-increment-proof.bend as Inc
import ./trunc-proof.bend as T
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shift_flag(s: Bool) -> N.le(U32.to_nat(F.u01(s)),1n):
  match s:
    case False{}: {==}
    case True{}: {==}

def even_low(r: Nat,fit: N.lt(r,2n)) -> {Nat.is_eq(r,0n) == Bool.not(Nat.is_eq(r,1n)) : Bool}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n+k: Empty.absurd({Nat.is_eq(2n+k,0n) == Bool.not(Nat.is_eq(2n+k,1n)) : Bool},N.lt_zero(k,fit))

def parity(+base: Nat,+half: Nat,+a: U32,+b: U32,radix: {Nat.double(half) == base : Nat}) ->
    {Packed.parity(b) == Bool.not(Cell.odd(Inc.decode(base,F.W2{a,b}))) : Bool}:
  +w = U32.and(b,1)
  +q = U32.to_nat(b)
  +u = Nat.mod(q,2n)
  +rank = Field.mask_mod(b,1,{==})
  +left = Equal.trans(Bool,Packed.parity(b),Nat.is_eq(U32.to_nat(w),0n),Nat.is_eq(u,0n),L.u32_is_eq_nat(w,0),
    Equal.cong(Nat,Bool,t => Nat.is_eq(t,0n),U32.to_nat(w),u,rank))
  Equal.trans(Bool,Packed.parity(b),Nat.is_eq(u,0n),Bool.not(Cell.odd(Inc.decode(base,F.W2{a,b}))),left,
    Equal.trans(Bool,Nat.is_eq(u,0n),Bool.not(Cell.odd(q)),Bool.not(Cell.odd(Inc.decode(base,F.W2{a,b}))),even_low(u,N.mod_lt(q,1n)),
      Equal.cong(Bool,Bool,Bool.not,Cell.odd(q),Cell.odd(Inc.decode(base,F.W2{a,b})),Equal.sym(Bool,Cell.odd(Inc.decode(base,F.W2{a,b})),Cell.odd(q),Replay.parity(base,half,a,b,radix)))))

def delta(+e: Nat,+p: Nat,+q: Nat,+a: Nat,+t: Nat,+k: Nat,+x: Nat,+bias: Nat,+mid: Nat,
    spec: {Nat.add(a,p) == Nat.add(e,q) : Nat},split: {Nat.add(p,mid) == bias : Nat},
    position: {Nat.add(Nat.add(k,x),t) == Nat.add(mid,e) : Nat}) -> {Nat.add(a,bias) == Nat.add(k,Nat.add(x,Nat.add(q,t))) : Nat}:
  +K = Nat.add(k,t)
  +u = Nat.add(Nat.add(k,x),t)
  +v = Nat.add(K,x)
  +span = Nat.add(mid,e)
  +ledger = Equal.trans(Nat,v,u,span,Equal.sym(Nat,u,v,Sums.sum_swap(k,x,t)),position)
  +p1 = Nat.add(a,bias)
  +p2 = Nat.add(K,Nat.add(x,q))
  +p3 = Nat.add(k,Nat.add(t,Nat.add(x,q)))
  +p4 = Nat.add(k,Nat.add(x,Nat.add(t,q)))
  +p5 = Nat.add(k,Nat.add(x,Nat.add(q,t)))
  Equal.trans(Nat,p1,p2,p5,Exp.matching_step(a,bias,p,mid,e,q,K,x,split,spec,ledger),
    Equal.trans(Nat,p2,p3,p5,N.add_assoc(k,t,Nat.add(x,q)),
      Equal.trans(Nat,p3,p4,p5,Equal.cong(Nat,Nat,u => Nat.add(k,u),Nat.add(t,Nat.add(x,q)),Nat.add(x,Nat.add(t,q)),Algebra.swap_sum(t,x,q)),
        Equal.cong(Nat,Nat,u => Nat.add(k,Nat.add(x,u)),Nat.add(t,q),Nat.add(q,t),N.add_comm(t,q)))))

def coefficient_at(+radix: Nat,+base: Nat,+h: U32,+l: U32,+m: Nat,
    proof: {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{Fields.high(h),l}) : Nat} & Canon.canonical(Packed.coeff(h,l),radix),
    rank: {Inc.decode(base,F.W2{Fields.high(h),l}) == m : Nat}) -> {Big.value(radix,Packed.coeff(h,l)) == m : Nat}:
  (value,_) = proof
  Equal.trans(Nat,Big.value(radix,Packed.coeff(h,l)),Inc.decode(base,F.W2{Fields.high(h),l}),m,value,rank)

def coefficient(+radix: Nat,+base: Nat,+h: U32,+l: U32,+m: Nat,word: {L.pow2(32n) == base : Nat},half: {L.pow2(16n) == radix : Nat},
    square: {Nat.mul(radix,radix) == base : Nat},pos: N.lt(0n,radix),rank: {Inc.decode(base,F.W2{Fields.high(h),l}) == m : Nat}) ->
    {Big.value(radix,Packed.coeff(h,l)) == m : Nat}:
  coefficient_at(radix,base,h,l,m,Mantissa.exact(Fields.high(h),l,radix,base,half,word,square,pos),rank)

def seed(+radix: Nat,+base: Nat,+h: U32,+l: U32,+m: Nat,+be: U32,+t: U32,
    coeff: {Big.value(radix,Packed.coeff(h,l)) == m : Nat},be_eq: {Fields.biased(h) == be : U32},t_eq: {Packed.adjust(h,l) == t : U32},
    be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n),word: {L.pow2(32n) == base : Nat}) ->
    {Print.seed(radix,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)) == Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t)) : Sc.Ratio}:
  +f = Packed.coeff(h,l)
  +model = Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t))
  +raw = Print.seed(radix,f,Fields.biased(h),Packed.adjust(h,l))
  +biased = Print.seed(radix,f,be,Packed.adjust(h,l))
  +adjusted = Print.seed(radix,f,be,t)
  Equal.trans(Sc.Ratio,raw,biased,model,Equal.cong(U32,Sc.Ratio,u => Print.seed(radix,f,u,Packed.adjust(h,l)),Fields.biased(h),be,be_eq),
    Equal.trans(Sc.Ratio,biased,adjusted,model,Equal.cong(U32,Sc.Ratio,u => Print.seed(radix,f,be,u),Packed.adjust(h,l),t,t_eq),
      Seed.native(radix,f,be,t,m,coeff,Shifts.exact(be,t,base,word,be_fit,t_fit))))

def finite_window(+h: U32,+l: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+big: Bool,+zero: Bool,
    finite: {big == False{} : Bool},nonzero: {zero == False{} : Bool},
    in_cell: M.midpoint_with(False{},False{},h,l,C,D,z,o,radix)) -> M.midpoint_with(big,zero,h,l,C,D,z,o,radix):
  %Equal.sym(Bool,big,False{},finite) : M.midpoint_with(_,zero,h,l,C,D,z,o,radix)
  %Equal.sym(Bool,zero,False{},nonzero) : M.midpoint_with(False{},_,h,l,C,D,z,o,radix)
  in_cell

def finite(+s: U32,+h: U32,+l: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,sgn: {Bits.sign(h) == s : U32},
    fin: {M.exponent_all(h) == False{} : Bool},nonzero: {Packed.zero(h,l) == False{} : Bool},
    in_cell: M.midpoint_with(False{},False{},h,l,C,D,z,o,radix)) ->
    M.rne_with(s,C,D,z,o,radix,F.F64{h,l}):
  (sgn,finite_window(h,l,C,D,z,o,radix,M.exponent_all(h),Packed.zero(h,l),fin,nonzero,in_cell))

def seed_radix(+from: Nat,+radix: Nat,+h: U32,+l: U32,+model: Sc.Ratio,
    eq: {from == radix : Nat},proof: {Print.seed(radix,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)) == model : Sc.Ratio}) ->
    {Print.seed(from,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)) == model : Sc.Ratio}:
  Equal.trans(Sc.Ratio,Print.seed(from,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),
    Print.seed(radix,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),model,
    Equal.cong(Nat,Sc.Ratio,r => Print.seed(r,Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)),from,radix,eq),proof)

def final_seed(+base: Nat,+radix: Nat,+h: U32,+l: U32,+m: Nat,+be: U32,+t: U32,
    +pow16: {L.pow2(16n) == radix : Nat},+word: {L.pow2(32n) == base : Nat},square: {Nat.mul(radix,radix) == base : Nat},
    pos: N.lt(0n,radix),be_eq: {Fields.biased(h) == be : U32},t_eq: {Packed.adjust(h,l) == t : U32},be_fit: N.le(U32.to_nat(be),2046n),t_fit: N.le(U32.to_nat(t),1n),
    rank: {Inc.decode(base,F.W2{Fields.high(h),l}) == m : Nat}) ->
    {Print.seed(L.pow2(16n),Packed.coeff(h,l),Fields.biased(h),Packed.adjust(h,l)) == Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t)) : Sc.Ratio}:
  +model = Seed.model(m,Offset.plus(be,1075),Nat.add(Offset.minus(be,1075),U32.to_nat(t)),U32.to_nat(t))
  seed_radix(L.pow2(16n),radix,h,l,model,pow16,
    seed(radix,base,h,l,m,be,t,coefficient(radix,base,h,l,m,word,pow16,square,pos,rank),be_eq,t_eq,be_fit,t_fit,word))
