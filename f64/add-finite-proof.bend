import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./add-special-proof.bend as Special
import ./add-finite-operand-proof.bend as In
import ./add-finite-bounds-proof.bend as Bound
import ./add-finite-ledger-proof.bend as Fin
import ./add-finite-result-proof.bend as Out
import ./add-operand-order-proof.bend as Op
import ./add-ord-exp-proof.bend as Exp
import ./add-mag-word-proof.bend as Mag
import ./decimal-reader-left-wide-proof.bend as Wide
import ./add-normalize-proof.bend as Norm
import ./add-dyadic-proof.bend as D
import ./decimal-nearest-proof.bend as W2
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-printer-packed-proof.bend as Packed
import ./mul-unpack-proof.bend as Parts
import ./mul-round-model.bend as R
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Setup<-base: Nat,-lim: Nat,-cap: Nat,-half: Nat,-hidden: Nat,-max: Nat> is Data:
  Setup{shape: Norm.Shape<base,lim,cap,half>,hidden_pow: {L.pow2(52n) == hidden : Nat},max_pow: {L.pow2(53n) == max : Nat},
    hidden_limb: {Nat.mul(L.pow2(20n),base) == hidden : Nat},width: {Nat.mul(hidden,2n) == max : Nat}}

type Packer<-base: Nat,-cap: Nat,-bias: Nat> is Type:
  Packer{at: @+h: U32 -> @+out: F.F64 -> @+C: Nat -> Out.Emit(base,cap,Bits.sign(h),out,C,bias)}

def emission(+base: Nat,+cap: Nat,+bias: Nat,+h: U32,+out: F.F64,+C: Nat,pack: Packer<base,cap,bias>) -> Out.Emit(base,cap,Bits.sign(h),out,C,bias):
  Packer{at} = pack
  at(h,out,C)

def run(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+same: Bool,+bias: Nat,
    setup: Setup<base,lim,cap,half,hidden,max>,a: In.Input<base,hidden,max,ah,al>,b: In.Input<base,hidden,max,bh,bl>,
    exps: N.le(U32.to_nat(Parts.exponent(bh)),U32.to_nat(Parts.exponent(ah))),order: N.le(In.scaled(base,bh,bl),In.scaled(base,ah,al))) ->
    Fin.Finite<base,cap,Bits.sign(ah),F.add.de(same,Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),U32.sub(Parts.exponent(ah),Parts.exponent(bh)),Parts.mantissa(bh,bl)),
      D.combine(same,In.extended(base,ah,al),In.extended(base,bh,bl)),bias>:
  Setup{shape,hidden_pow,+max_pow,_,_} = setup
  Norm.Shape{+word,+bp,half_word,+square,+cube,capacity,ceiling,cut,clear} = shape
  In.Input{apos,ar,alo,ahi,an,_} = a
  In.Input{_,+br,+blo,_,_,_} = b
  +ea = Parts.exponent(ah)
  +eb = Parts.exponent(bh)
  +ma = Parts.mantissa(ah,al)
  +mb = Parts.mantissa(bh,bl)
  +block = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  Fin.exact(base,lim,cap,half,max,same,Bits.sign(ah),ea,eb,ma,mb,bias,Norm.Shape{word,bp,half_word,square,cube,capacity,ceiling,cut,clear},
    Bound.radix(base,max,word,bp,square,cube,max_pow),block,alo,blo,Bound.exp_room(base,ea,word,ahi),exps,apos,ar,br,order,
    lt => Fin.Leading{Bound.normal_lead(base,ma,mb,hidden,max,block,hidden_pow,max_pow,Op.when_higher(U32.to_nat(ea),U32.to_nat(eb),4097n,W2.rank(base,ma),hidden,an,blo,lt),br)})

def extended_order(swap: Bool,+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    shape: Norm.Shape<base,lim,cap,half>,order: Mag.Ordered(swap,In.scaled(base,ah,al),In.scaled(base,bh,bl))) -> Mag.Ordered(swap,In.extended(base,ah,al),In.extended(base,bh,bl)):
  Norm.Shape{_,_,_,square,_,_,_,_,_} = shape
  +block = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  In.lift_order(swap,base,ah,al,bh,bl,Cast.lt_right_at(0n,L.pow2(64n),Nat.mul(base,base),block,Field.pow2_pos(64n)),order)

def positive(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+h: U32,+l: U32,
    shape: Norm.Shape<base,lim,cap,half>,a: In.Input<base,hidden,max,h,l>) -> N.lt(0n,In.extended(base,h,l)):
  Norm.Shape{_,_,_,square,_,_,_,_,_} = shape
  In.Input{pos,_,_,_,_,_} = a
  +block = Equal.trans(Nat,L.pow2(64n),Wide.square(base),Nat.mul(base,base),square,{==})
  In.positive(base,h,l,Cast.lt_right_at(0n,L.pow2(64n),Nat.mul(base,base),block,Field.pow2_pos(64n)),pos)

def selected(swap: Bool,+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+bias: Nat,
    +setup: Setup<base,lim,cap,half,hidden,max>,+shape: Norm.Shape<base,lim,cap,half>,+a: In.Input<base,hidden,max,ah,al>,+b: In.Input<base,hidden,max,bh,bl>,
    +order: Mag.Ordered(swap,In.scaled(base,ah,al),In.scaled(base,bh,bl)),exps: Exp.ShiftOrder(swap,U32.to_nat(Parts.exponent(ah)),U32.to_nat(Parts.exponent(bh))),pack: Packer<base,cap,bias>) ->
    M.finite_nonzero(U32.is_eq(Bits.sign(ah),Bits.sign(bh)),Bits.sign(ah),Bits.sign(bh),In.extended(base,ah,al),In.extended(base,bh,bl),L.pow2(bias),
      F.add.ord(swap,Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl))):
  match swap:
    case False{}:
      +sa = Bits.sign(ah)
      +sb = Bits.sign(bh)
      +same = U32.is_eq(sa,sb)
      +x = In.extended(base,ah,al)
      +y = In.extended(base,bh,bl)
      +out = F.add.ord(False{},sa,Parts.exponent(ah),Parts.mantissa(ah,al),sb,Parts.exponent(bh),Parts.mantissa(bh,bl))
      Out.no_swap(same,base,cap,sa,sb,x,y,out,bias,positive(base,lim,cap,half,hidden,max,ah,al,shape,a),extended_order(False{},base,lim,cap,half,ah,al,bh,bl,shape,order),
        run(base,lim,cap,half,hidden,max,ah,al,bh,bl,same,bias,setup,a,b,exps,order),emission(base,cap,bias,ah,out,D.combine(same,x,y),pack))
    case True{}:
      +sa = Bits.sign(ah)
      +sb = Bits.sign(bh)
      +same = U32.is_eq(sb,sa)
      +x = In.extended(base,ah,al)
      +y = In.extended(base,bh,bl)
      +out = F.add.ord(True{},sa,Parts.exponent(ah),Parts.mantissa(ah,al),sb,Parts.exponent(bh),Parts.mantissa(bh,bl))
      +flip = Special.eq_comm(sa,sb)
      %Equal.sym(Bool,U32.is_eq(sa,sb),same,flip) : M.finite_nonzero(_,sa,sb,x,y,L.pow2(bias),out)
      Out.swap(same,base,cap,sa,sb,x,y,out,bias,flip,positive(base,lim,cap,half,hidden,max,bh,bl,shape,b),extended_order(True{},base,lim,cap,half,ah,al,bh,bl,shape,order),
        run(base,lim,cap,half,hidden,max,bh,bl,ah,al,same,bias,setup,b,a,exps,N.le_of_lt(In.scaled(base,ah,al),In.scaled(base,bh,bl),order)),emission(base,cap,bias,bh,out,D.combine(same,y,x),pack))

def magnitude(+base: Nat,+hidden: Nat,+max: Nat,+h: U32,+l: U32,a: In.Input<base,hidden,max,h,l>) -> {In.extended(base,h,l) == M.magnitude_at(base,h,l) : Nat}:
  In.Input{_,_,_,_,_,eq} = a
  eq

def from_inputs(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,+bias: Nat,
    +setup: Setup<base,lim,cap,half,hidden,max>,+shape: Norm.Shape<base,lim,cap,half>,word: {L.pow2(32n) == base : Nat},width: {Nat.mul(hidden,2n) == max : Nat},
    +a: In.Input<base,hidden,max,ah,al>,+b: In.Input<base,hidden,max,bh,bl>,pack: Packer<base,cap,bias>) ->
    M.finite_nonzero(U32.is_eq(Bits.sign(ah),Bits.sign(bh)),Bits.sign(ah),Bits.sign(bh),M.magnitude_at(base,ah,al),M.magnitude_at(base,bh,bl),L.pow2(bias),
      F.add.fin(Bits.sign(ah),Parts.exponent(ah),Parts.mantissa(ah,al),Bits.sign(bh),Parts.exponent(bh),Parts.mantissa(bh,bl))):
  +ea = Parts.exponent(ah)
  +eb = Parts.exponent(bh)
  +ma = Parts.mantissa(ah,al)
  +mb = Parts.mantissa(bh,bl)
  +sa = Bits.sign(ah)
  +sb = Bits.sign(bh)
  +same = U32.is_eq(sa,sb)
  +x = In.extended(base,ah,al)
  +y = In.extended(base,bh,bl)
  +u = M.magnitude_at(base,ah,al)
  +v = M.magnitude_at(base,bh,bl)
  +out = F.add.fin(sa,ea,ma,sb,eb,mb)
  %magnitude(base,hidden,max,ah,al,a) : M.finite_nonzero(same,sa,sb,_,v,L.pow2(bias),out)
  %magnitude(base,hidden,max,bh,bl,b) : M.finite_nonzero(same,sa,sb,x,_,L.pow2(bias),out)
  selected(F.mag.lt(ea,ma,eb,mb),base,lim,cap,half,hidden,max,ah,al,bh,bl,bias,setup,shape,a,b,
    In.ordered(base,hidden,max,ah,al,bh,bl,word,width,a,b),Exp.exact(ea,eb,ma,mb),pack)