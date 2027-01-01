import Base
import ./f64.bend as F
import ./div-native-proof.bend as Native
import ./div-quotient-band-proof.bend as Band
import ./div-finite-input-proof.bend as Input
import ./div-round-route-proof.bend as Route
import ./div-round-model.bend as D
import ./div-dispatch-proof.bend as Dispatch
import ./div-exponent-proof.bend as Exp
import ./mul-round-model.bend as M
import ./mul-round-constants-proof.bend as Known
import ./mul-unpack-proof.bend as P
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-fast-floor-proof.bend as Cast
import ./round-forward-pack-consumer-proof.bend as Use
import ./trunc-direction-proof.bend as Sign
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def from_input(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+source: F.F64,+C: Nat,+T: Nat,format: Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,
    positive: N.lt(0n,T),input: Native.Input<base,F.u01(s),source,C,T,bias>) ->
    M.rne_with(F.u01(s),C,T,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source):
  Native.Input{+e,+q,+sticky,+d,+r,ratio,dp,fit,loss,band,room,step} = input
  Band.Bounds{low,high} = band
  +small = U32.is_lt(e,4097)
  +out = F.under(F.u01(s),e,q,sticky)
  proof = Route.exact(small,base,half,radix,limb,cap,bias,mid,zp,coef,op,s,e,q,sticky,C,T,d,r,format,room,low,high,dp,positive,fit,loss,{==},ratio)
  Use.move(F.u01(s),C,T,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,source,out,step,proof)

def floor_room(+base: Nat,+word: {L.pow2(32n) == base : Nat}) -> N.lt(1n+U32.to_nat(4097),base):
  +top = L.pow2(13n)
  +x = U32.to_nat(8192)
  +q = U32.to_nat(4097)
  +lt = Exp.lt(4097,8192,{==})
  +bound = N.succ_le_of_lt(q,x,lt)
  +hi = Cast.lt_right_at(top,L.pow2(32n),base,word,Field.pow2_lt(13n,32n,{==}))
  N.lt_of_le_of_lt(1n+q,x,base,bound,(%Equal.sym(Nat,x,top,Exp.fold13()) : N.lt(_,base); hi))

def from_prepared(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +s: Bool,+a: U32,+al: U32,+b: U32,+bl: U32,fmt: Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,
    prepared: Input.Prepared<base,F.u01(s),a,al,b,bl,bias>) ->
    M.rne_with(F.u01(s),D.scaled_operand(base,a,al),D.scaled_operand(base,b,bl),L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,
      F.div.k(F.u01(s),P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl))):
  Input.Prepared{positive,input} = prepared
  from_input(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,F.div.k(F.u01(s),P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl)),
    D.scaled_operand(base,a,al),D.scaled_operand(base,b,bl),fmt,positive,input)

def sign_at(+s: U32,+t: U32,+ea: U32,+ma: F.W2,+eb: U32,+mb: F.W2,+C: Nat,+T: Nat,+z: Nat,+o: Nat,+radix: Nat,eq: {s == t : U32},
    proof: M.rne_with(t,C,T,z,o,radix,F.div.k(t,ea,ma,eb,mb))) -> M.rne_with(s,C,T,z,o,radix,F.div.k(s,ea,ma,eb,mb)):
  %Equal.sym(U32,s,t,eq) : M.rne_with(_,C,T,z,o,radix,F.div.k(_,ea,ma,eb,mb))
  proof

type Inputs<-base: Nat,-half: Nat,-scale: Nat,-bias: Nat> is Data:
  Inputs{word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},power: {L.pow2(116n) == scale : Nat},
    bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    center: {Nat.add(U32.to_nat(5119),116n) == bias : Nat}}

def from_words(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+scale: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +a: U32,+al: U32,+b: U32,+bl: U32,inputs: Inputs<base,half,scale,bias>,fmt: Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>,
    finite: Dispatch.Finite(a,b),az: {Packed.zero(a,al) == False{} : Bool},bz: {Packed.zero(b,bl) == False{} : Bool}) ->
    M.rne_with(Dispatch.sign(a,b),D.scaled_operand(base,a,al),D.scaled_operand(base,b,bl),L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,
      F.div.k(Dispatch.sign(a,b),P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl))):
  Inputs{word,halfword,power,bp,two,three,center} = inputs
  (af,bf) = finite
  +s = Bool.xor(Sign.neg(a),Sign.neg(b))
  +C = D.scaled_operand(base,a,al)
  +T = D.scaled_operand(base,b,bl)
  input = Input.exact(base,half,scale,bias,F.u01(s),a,al,b,bl,word,halfword,power,bp,two,three,center,af,bf,az,bz)
  proof = from_prepared(base,half,radix,limb,cap,bias,mid,zp,coef,op,s,a,al,b,bl,fmt,input)
  sign_at(Dispatch.sign(a,b),F.u01(s),P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl),C,T,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,Known.sign(a,b),proof)

def exact(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+scale: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    +a: U32,+al: U32,+b: U32,+bl: U32,inputs: Inputs<base,half,scale,bias>,fmt: Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>) ->
    D.bits(base,L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,a,al,b,bl,F.F64.div(F.F64{a,al},F.F64{b,bl})):
  Dispatch.exact(a,al,b,bl,D.scaled_operand(base,a,al),D.scaled_operand(base,b,bl),L.pow2(zp),Nat.mul(coef,L.pow2(op)),radix,
    from_words(base,half,radix,limb,cap,scale,bias,mid,zp,coef,op,a,al,b,bl,inputs,fmt))
