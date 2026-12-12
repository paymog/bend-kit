import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./mul-round-model.bend as R
import ./add-special-proof.bend as Special
import ./add-finite-proof.bend as Fin
import ./add-finite-operand-proof.bend as In
import ./add-normalize-proof.bend as Norm
import ./decimal-quotient-word-proof.bend as W
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-printer-packed-proof.bend as Packed
import ./mul-unpack-proof.bend as Parts
import ./decimal-fast-capacity-proof.bend as Capacity
import ./round-unit-add-proof.bend as Sign
import ./trunc-direction-proof.bend as Dir
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-pack-proof.bend as Pack
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def direct(+s: U32,+C: Nat,+D: Nat,out: F.F64,
    proof: R.rne_with(s,C,D,L.pow2(1075n),Nat.mul(Nat.sub(L.pow2(54n),1n),L.pow2(970n)),L.pow2(16n),out)) -> M.rounds(s,C,D,out):
  match out:
    case F.F64{+h,+l}:
      (sign,midpoint) = proof
      (sign,midpoint)

def at_sign(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+s: Bool,+out: F.F64,+C: Nat,
    plan: Pack.Plan<base,half,L.pow2(16n),lim,cap,U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,Nat.sub(L.pow2(54n),1n),970n>,
    normalized: Ledger.Normalized<base,cap,F.u01(s),out,C,L.pow2(U32.to_nat(5235)),U32.to_nat(5235)>) ->
    M.rounds(F.u01(s),C,L.pow2(U32.to_nat(5235)),out):
  direct(F.u01(s),C,L.pow2(U32.to_nat(5235)),out,
    Pack.exact(base,half,L.pow2(16n),lim,cap,U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,Nat.sub(L.pow2(54n),1n),970n,s,out,C,L.pow2(U32.to_nat(5235)),
      Field.pow2_pos(U32.to_nat(5235)),normalized,plan))

def emit(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+h: U32,+out: F.F64,+C: Nat,
    plan: Pack.Plan<base,half,L.pow2(16n),lim,cap,U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,Nat.sub(L.pow2(54n),1n),970n>,
    normalized: Ledger.Normalized<base,cap,Bits.sign(h),out,C,L.pow2(U32.to_nat(5235)),U32.to_nat(5235)>) -> M.rounds(Bits.sign(h),C,L.pow2(U32.to_nat(5235)),out):
  +s = Dir.neg(h)
  +eq = Equal.trans(U32,Bits.sign(h),U32.shrn(h,31n),F.u01(s),{==},Sign.sign(h))
  %Equal.sym(U32,Bits.sign(h),F.u01(s),eq) : M.rounds(_,C,L.pow2(U32.to_nat(5235)),out)
  at_sign(base,lim,cap,half,s,out,C,plan,(%eq : Ledger.Normalized<base,cap,_,out,C,L.pow2(U32.to_nat(5235)),U32.to_nat(5235)>; normalized))

def half_cube(+half: Nat,+base: Nat) -> {Nat.mul(half,Wide.cube(base)) == W.room(half,base) : Nat}:
  +bb = Nat.mul(base,base)
  +hb = Nat.mul(half,base)
  Equal.trans(Nat,Nat.mul(half,Nat.mul(bb,base)),Nat.mul(Nat.mul(half,bb),base),W.room(half,base),
    Equal.sym(Nat,Nat.mul(Nat.mul(half,bb),base),Nat.mul(half,Nat.mul(bb,base)),N.mul_assoc(half,bb,base)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,base),Nat.mul(half,bb),Nat.mul(hb,base),Equal.sym(Nat,Nat.mul(hb,base),Nat.mul(half,bb),N.mul_assoc(half,base,base))))

def setup_at(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,
    +word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),+half_word: {L.pow2(31n) == half : Nat},
    square: {L.pow2(64n) == Wide.square(base) : Nat},+cube: {L.pow2(96n) == Wide.cube(base) : Nat},capacity: {L.pow2(128n) == Wide.capacity(base) : Nat},
    ceiling: {L.pow2(117n) == cap : Nat},cut: {cap == Nat.mul(lim,Wide.cube(base)) : Nat},
    +hidden_pow: {L.pow2(52n) == hidden : Nat},+max_pow: {L.pow2(53n) == max : Nat}) -> Fin.Setup<base,lim,cap,half,hidden,max>:
  +h = Capacity.mul_power(20n,32n,52n,L.pow2(20n),base,{==},word,{==})
  +w = Capacity.mul_power(52n,1n,53n,hidden,2n,hidden_pow,{==},{==})
  +product = Equal.trans(Nat,L.pow2(127n),Nat.mul(half,Wide.cube(base)),W.room(half,base),
    Capacity.mul_power(31n,96n,127n,half,Wide.cube(base),half_word,cube,{==}),half_cube(half,base))
  Fin.Setup{Norm.Shape{word,bp,half_word,square,cube,capacity,ceiling,Equal.sym(Nat,cap,Nat.mul(lim,Wide.cube(base)),cut),product},hidden_pow,max_pow,
    Equal.trans(Nat,Nat.mul(L.pow2(20n),base),L.pow2(52n),hidden,Equal.sym(Nat,L.pow2(52n),Nat.mul(L.pow2(20n),base),h),hidden_pow),
    Equal.trans(Nat,Nat.mul(hidden,2n),L.pow2(53n),max,Equal.sym(Nat,L.pow2(53n),Nat.mul(hidden,2n),w),max_pow)}

def finite_at(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+bias: Nat,
    +shape: Norm.Shape<base,lim,cap,half>,+hidden_pow: {L.pow2(52n) == hidden : Nat},+max_pow: {L.pow2(53n) == max : Nat},
    +hidden_limb: {Nat.mul(L.pow2(20n),base) == hidden : Nat},+width: {Nat.mul(hidden,2n) == max : Nat},+word: {L.pow2(32n) == base : Nat},+bp: N.lt(0n,base),
    +square: {L.pow2(64n) == Nat.mul(base,base) : Nat},pack: Fin.Packer<base,cap,bias>,
    af: {R.exponent_all(ah) == False{} : Bool},bf: {R.exponent_all(bh) == False{} : Bool},az: {Packed.zero(ah,al) == False{} : Bool},bz: {Packed.zero(bh,bl) == False{} : Bool}) ->
    M.finite_nonzero(U32.is_eq(Bits.sign(ah),Bits.sign(bh)),Bits.sign(ah),Bits.sign(bh),M.magnitude_at(base,ah,al),M.magnitude_at(base,bh,bl),L.pow2(bias),
      F.add.fin(Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl))):
  Fin.from_inputs(base,lim,cap,half,hidden,max,ah,al,bh,bl,bias,Fin.Setup{shape,hidden_pow,max_pow,hidden_limb,width},shape,word,width,
    In.exact(base,hidden,max,ah,al,bp,word,hidden_limb,square,max_pow,af,az),In.exact(base,hidden,max,bh,bl,bp,word,hidden_limb,square,max_pow,bf,bz),pack)

def block_at(+base: Nat,square: {L.pow2(64n) == Wide.square(base) : Nat}) -> {L.pow2(64n) == Nat.mul(base,base) : Nat}:
  Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})

def finite_model(+base: Nat,+bias: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+s: U32,+t: U32,+out: F.F64,
    proof: M.finite_nonzero(U32.is_eq(s,t),s,t,M.magnitude_at(base,ah,al),M.magnitude_at(base,bh,bl),L.pow2(bias),out)) ->
    M.finite(False{},False{},ah,al,bh,bl,s,t,base,bias,out):
  proof

def nonzero(+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    cfg: Fin.Setup<L.pow2(32n),lim,cap,half,hidden,max>,pack: Fin.Packer<L.pow2(32n),cap,U32.to_nat(5235)>,
    af: {R.exponent_all(ah) == False{} : Bool},bf: {R.exponent_all(bh) == False{} : Bool},az: {Packed.zero(ah,al) == False{} : Bool},bz: {Packed.zero(bh,bl) == False{} : Bool}) ->
    M.finite(False{},False{},ah,al,bh,bl,Bits.sign(ah),Bits.sign(bh),L.pow2(32n),U32.to_nat(5235),F.add.fin(Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl))):
  Fin.Setup{shape,hidden_pow,max_pow,hidden_limb,width} = cfg
  Norm.Shape{+word,+bp,half_word,+square,cube,capacity,ceiling,cut,clear} = shape
  +block = block_at(L.pow2(32n),square)
  finite_model(L.pow2(32n),U32.to_nat(5235),ah,al,bh,bl,Bits.sign(ah),Bits.sign(bh),F.add.fin(Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl)),
    finite_at(L.pow2(32n),lim,cap,half,hidden,max,ah,al,bh,bl,U32.to_nat(5235),
      Norm.Shape{word,bp,half_word,square,cube,capacity,ceiling,cut,clear},hidden_pow,max_pow,hidden_limb,width,word,bp,block,pack,af,bf,az,bz))

def packed(+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    cfg: Fin.Setup<L.pow2(32n),lim,cap,half,hidden,max>,
    plan: Pack.Plan<L.pow2(32n),half,L.pow2(16n),lim,cap,U32.to_nat(5235),U32.to_nat(4160),64n,63n,1075n,Nat.sub(L.pow2(54n),1n),970n>) ->
    M.Correct(L.pow2(32n),U32.to_nat(5235),F.F64{ah,al},F.F64{bh,bl},F.F64.add(F.F64{ah,al},F.F64{bh,bl})):
  +base = L.pow2(32n)
  Special.exact(base,U32.to_nat(5235),ah,al,bh,bl,{==},af => bf => az => bz => nonzero(lim,cap,half,hidden,max,ah,al,bh,bl,cfg,
    Fin.Packer{h => out => C => ledger => emit(base,lim,cap,half,h,out,C,plan,ledger)},af,bf,az,bz))
