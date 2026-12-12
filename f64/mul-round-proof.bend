import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-unpack-proof.bend as Parts
import ./trunc-direction-proof.bend as Direction
import ./mul-operand-proof.bend as Operand
import ./mul-dispatch-proof.bend as Dispatch
import ./mul-native-ratio-proof.bend as Ratio
import ./mul-normalize-proof.bend as Normalize
import ./mul-round-constants-proof.bend as Known
import ./mul-round-radix-proof.bend as Radix
import ./mul-round-plan-proof.bend as Plan
import ./round-forward-pack-proof.bend as Pack
import ./decimal-reader-left-wide-proof.bend as Wide
import ./mul-product-proof.bend as Product
import ./decimal-printer-packed-proof.bend as Packed
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def signed(+s: U32,+t: U32,+C: Nat,+D: Nat,+z: Nat,+o: Nat,+radix: Nat,+e: U32,+w: F.W4,+out: F.F64,
    eq: {s == t : U32},packed: {F.under(s,e,w,False{}) == out : F.F64},
    proof: M.rne_with(t,C,D,z,o,radix,F.under(t,e,w,False{}))) -> M.rne_with(s,C,D,z,o,radix,out):
  %packed : M.rne_with(s,C,D,z,o,radix,_)
  %Equal.sym(U32,s,t,eq) : M.rne_with(_,C,D,z,o,radix,F.under(_,e,w,False{}))
  proof

def finite_at(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,+gap: Nat,
    +a: U32,+al: U32,+b: U32,+bl: U32,
    af: {M.exponent_all(a) == False{} : Bool},bf: {M.exponent_all(b) == False{} : Bool},
    az: {Packed.zero(a,al) == False{} : Bool},bz: {Packed.zero(b,bl) == False{} : Bool},
    layout: Radix.Layout<base,radix,half,limb,cap>,plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    stitch: {Nat.add(Nat.add(U32.to_nat(1075),U32.to_nat(1075)),Nat.add(U32.to_nat(4096),U32.to_nat(4096))) == Nat.add(gap,U32.to_nat(5119)) : Nat},
    place: {Nat.add(gap,12n) == bias : Nat}) ->
    M.rne_with(Dispatch.sign(a,b),M.numerator_at(base,a,al,b,bl),M.denominator(a,b),L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,Dispatch.significands(a,al,b,bl)):
  Radix.Layout{+word,_,_,square,+cube,bp,_,_,_,digit,range,_,_,_,cap_power,cap_rank} = layout
  +s = Bool.xor(Direction.neg(a),Direction.neg(b))
  +e = Ratio.exp(a,b)
  +w = Ratio.raw(a,al,b,bl)
  +C = M.numerator_at(base,a,al,b,bl)
  +D = M.denominator(a,b)
  +raw_cube = Equal.trans(Nat,L.pow2(96n),Wide.cube(base),Nat.mul(Nat.mul(base,base),base),cube,{==})
  +limit = Equal.trans(Nat,L.pow2(128n),Wide.capacity(base),Product.capacity(base),Radix.capacity_at(base,word,cube),{==})
  norm = Normalize.raw(base,radix,cap,limb,F.u01(s),a,al,b,bl,bias,gap,digit,range,word,square,raw_cube,
    limit,cap_power,cap_rank,bp,stitch,place,az,bz,Operand.exact(base,a,al,word,af),Operand.exact(base,b,bl,word,bf))
  result = Pack.exact(base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op,s,F.under(F.u01(s),e,w,False{}),C,D,
    Field.pow2_pos(Nat.add(M.pow_den(a),M.pow_den(b))),norm,plan)
  signed(Dispatch.sign(a,b),F.u01(s),C,D,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,e,w,Dispatch.significands(a,al,b,bl),Known.sign(a,b),{==},result)

def bits(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,+gap: Nat,
    +a: U32,+al: U32,+b: U32,+bl: U32,layout: Radix.Layout<base,radix,half,limb,cap>,
    plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>,
    stitch: {Nat.add(Nat.add(U32.to_nat(1075),U32.to_nat(1075)),Nat.add(U32.to_nat(4096),U32.to_nat(4096))) == Nat.add(gap,U32.to_nat(5119)) : Nat},
    place: {Nat.add(gap,12n) == bias : Nat}) ->
    M.Correct_at(base,zp,coef,op,radix,F.F64{a,al},F.F64{b,bl},F.F64.mul(F.F64{a,al},F.F64{b,bl})):
  Dispatch.with_ratio(a,al,b,bl,M.numerator_at(base,a,al,b,bl),M.denominator(a,b),L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,
    af => bf => az => bz =>
      finite_at(base,half,radix,limb,cap,bias,mid,zp,coef,op,gap,a,al,b,bl,af,bf,az,bz,layout,plan,stitch,place))

def exact(a: F.F64,b: F.F64) -> M.Correct_at(L.pow2(32n),1075n,Nat.sub(L.pow2(54n),1n),970n,L.pow2(16n),a,b,F.F64.mul(a,b)):
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}:
      bits(L.pow2(32n),U32.to_nat(2147483648),L.pow2(16n),L.pow2(21n),L.pow2(117n),U32.to_nat(5235),U32.to_nat(4160),1075n,Nat.sub(L.pow2(54n),1n),970n,U32.to_nat(5223),
        ah,al,bh,bl,Radix.native(),Plan.native(),Known.stitch(L.pow2(32n),{==}),
        Known.add_ranks(5223,12,5235,U32.to_nat(5223),12n,L.pow2(32n),{==},{==},{==},{==},{==},{==}))
