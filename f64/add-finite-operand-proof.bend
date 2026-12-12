import Base
import ./f64.bend as F
import ./add-round-model.bend as M
import ./add-mag-word-proof.bend as Mag
import ./add-mag-scale-proof.bend as Scale
import ./add-operand-order-proof.bend as Bound
import ./add-ord-exp-proof.bend as Exp
import ./add-native-align-proof.bend as Align
import ./add-ordered-proof.bend as Ordered
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-grid-proof.bend as Grid
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-cache-product-interval-proof.bend as LE
import ./mul-unpack-proof.bend as Parts
import ./mul-operand-proof.bend as Native
import ./mul-round-model.bend as R
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-retained-proof.bend as Strict
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def scaled(+base: Nat,+h: U32,+l: U32) -> Nat:
  Nat.mul(W2.rank(base,Parts.mantissa(h,l)),L.pow2(U32.to_nat(Parts.exponent(h))))

def extended(+base: Nat,+h: U32,+l: U32) -> Nat:
  Nat.mul(W4.rank(Align.extend(Parts.mantissa(h,l)),base),L.pow2(U32.to_nat(Parts.exponent(h))))

type Input<-base: Nat,-hidden: Nat,-max: Nat,-h: U32,-l: U32> is Data:
  Input{positive: N.lt(0n,W2.rank(base,Parts.mantissa(h,l))),high: N.lt(W2.rank(base,Parts.mantissa(h,l)),max),
    min_exp: N.le(4097n,U32.to_nat(Parts.exponent(h))),max_exp: N.le(U32.to_nat(Parts.exponent(h)),U32.to_nat(6142)),
    normal: Bound.Normality<U32.to_nat(Parts.exponent(h)),4097n,W2.rank(base,Parts.mantissa(h,l)),hidden>,
    magnitude: {extended(base,h,l) == M.magnitude_at(base,h,l) : Nat}}

def decoded(+base: Nat,+hidden: Nat,+max: Nat,+h: U32,+l: U32,bp: N.lt(0n,base),
    power: {Nat.mul(L.pow2(20n),base) == hidden : Nat},block: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    max_pow: {L.pow2(53n) == max : Nat},+finite: {R.exponent_all(h) == False{} : Bool},zero: {Packed.zero(h,l) == False{} : Bool},
    native: Native.Finite<base,h,l>) -> Input<base,hidden,max,h,l>:
  Native.Finite{nz,rank,exponent,lo,hi} = native
  Input{Bound.positive(base,h,l,bp,zero,nz),Cast.lt_right_at(W2.rank(base,Parts.mantissa(h,l)),L.pow2(53n),max,max_pow,rank),lo,hi,
    Bound.normality(base,h,l,hidden,finite,power),Exp.magnitude(base,h,l,Nat.add(U32.to_nat(Fields.biased(h)),4160n),block,Exp.model_exponent(h,exponent))}

def exact(+base: Nat,+hidden: Nat,+max: Nat,+h: U32,+l: U32,bp: N.lt(0n,base),
    word: {L.pow2(32n) == base : Nat},power: {Nat.mul(L.pow2(20n),base) == hidden : Nat},block: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    max_pow: {L.pow2(53n) == max : Nat},+finite: {R.exponent_all(h) == False{} : Bool},zero: {Packed.zero(h,l) == False{} : Bool}) -> Input<base,hidden,max,h,l>:
  decoded(base,hidden,max,h,l,bp,power,block,max_pow,finite,zero,Native.exact(base,h,l,word,finite))

def ordered(+base: Nat,+hidden: Nat,+max: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,word: {L.pow2(32n) == base : Nat},+width: {Nat.mul(hidden,2n) == max : Nat},
    a: Input<base,hidden,max,ah,al>,b: Input<base,hidden,max,bh,bl>) ->
    Mag.Ordered(F.mag.lt(Parts.exponent(ah),Parts.mantissa(ah,al),Parts.exponent(bh),Parts.mantissa(bh,bl)),scaled(base,ah,al),scaled(base,bh,bl)):
  Input{_,ar,alo,_,an,_} = a
  Input{_,br,blo,_,bn,_} = b
  +am = Parts.mantissa(ah,al)
  +bm = Parts.mantissa(bh,bl)
  +ea = Parts.exponent(ah)
  +eb = Parts.exponent(bh)
  +ax = W2.rank(base,am)
  +bx = W2.rank(base,bm)
  +max2 = Nat.mul(hidden,2n)
  +cut = Equal.sym(Nat,max2,max,width)
  Scale.exact(base,ea,eb,am,bm,hidden,word,Cast.lt_right_at(ax,max,max2,cut,ar),Cast.lt_right_at(bx,max,max2,cut,br),
    lt => Bound.when_higher(U32.to_nat(ea),U32.to_nat(eb),4097n,ax,hidden,an,blo,lt),
    lt => Bound.when_higher(U32.to_nat(eb),U32.to_nat(ea),4097n,bx,hidden,bn,alo,lt))

def lift_at(swap: Bool,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+k: Nat,
    ax: {a == Nat.mul(x,k) : Nat},bx: {b == Nat.mul(y,k) : Nat},bp: N.lt(0n,k),order: Mag.Ordered(swap,x,y)) -> Mag.Ordered(swap,a,b):
  match swap:
    case True{}:
      %Equal.sym(Nat,a,Nat.mul(x,k),ax) : N.lt(_,b)
      Cast.lt_right_at(Nat.mul(x,k),Nat.mul(y,k),b,Equal.sym(Nat,b,Nat.mul(y,k),bx),Strict.scale_strict(x,y,k,bp,order))
    case False{}:
      LE.le_left_at(b,Nat.mul(y,k),a,bx,LE.le_right_at(Nat.mul(y,k),Nat.mul(x,k),a,Equal.sym(Nat,a,Nat.mul(x,k),ax),N.mul_le_mul_right(y,x,k,order)))

def lift_order(swap: Bool,+base: Nat,+ah: U32,+al: U32,+bh: U32,+bl: U32,
    bp: N.lt(0n,Nat.mul(base,base)),order: Mag.Ordered(swap,scaled(base,ah,al),scaled(base,bh,bl))) -> Mag.Ordered(swap,extended(base,ah,al),extended(base,bh,bl)):
  +a = extended(base,ah,al)
  +b = extended(base,bh,bl)
  +x = scaled(base,ah,al)
  +y = scaled(base,bh,bl)
  +k = Nat.mul(base,base)
  +ax = Ordered.scale_at(base,U32.to_nat(Parts.exponent(ah)),Parts.mantissa(ah,al))
  +bx = Ordered.scale_at(base,U32.to_nat(Parts.exponent(bh)),Parts.mantissa(bh,bl))
  lift_at(swap,a,b,x,y,k,ax,bx,bp,order)

def positive(+base: Nat,+h: U32,+l: U32,bp: N.lt(0n,Nat.mul(base,base)),rank: N.lt(0n,W2.rank(base,Parts.mantissa(h,l)))) -> N.lt(0n,extended(base,h,l)):
  +e = U32.to_nat(Parts.exponent(h))
  +m = Parts.mantissa(h,l)
  +n = W4.rank(Align.extend(m),base)
  +q = W2.rank(base,m)
  +b = Nat.mul(base,base)
  +p = Grid.mul_pos(q,b,rank,bp)
  Grid.mul_pos(n,L.pow2(e),Cast.lt_right_at(0n,Nat.mul(q,b),n,Equal.sym(Nat,n,Nat.mul(q,b),Align.extended(base,m)),p),Field.pow2_pos(e))