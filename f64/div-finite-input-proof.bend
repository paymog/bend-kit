import Base
import ./f64.bend as F
import ./div-native-proof.bend as Native
import ./div-exponent-proof.bend as Exp
import ./div-ratio-proof.bend as Ratio
import ./div-normalize-proof.bend as Norm
import ./div-round-model.bend as M
import ./round-forward-ledger-proof.bend as Ledger
import ./mul-unpack-proof.bend as P
import ./mul-operand-proof.bend as Operand
import ./decimal-nearest-proof.bend as W
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent_shape(+x: Nat,+ea: Nat,+eb: Nat,+a: Nat,+b: Nat,+c: Nat,+k: Nat,+g: Nat,+pad: Nat,
    native: {Nat.add(x,eb) == Nat.add(Nat.add(ea,c),k) : Nat},an: {ea == Nat.add(a,pad) : Nat},bn: {eb == Nat.add(b,pad) : Nat},
    kn: {k == g : Nat}) -> {Nat.add(x,Nat.add(b,pad)) == Nat.add(Nat.add(Nat.add(a,pad),c),g) : Nat}:
  %an : {Nat.add(x,Nat.add(b,pad)) == Nat.add(Nat.add(_,c),g) : Nat}
  %bn : {Nat.add(x,_) == Nat.add(Nat.add(ea,c),g) : Nat}
  %kn : {Nat.add(x,eb) == Nat.add(Nat.add(ea,c),_) : Nat}
  native

def output_ratio(+base: Nat,+ma: F.W2,+mb: F.W2,+den: F.W2,+a: Nat,+b: Nat,+k: Nat,+e: Nat,+scale: Nat,+bias: Nat,+stride: Nat,+off: Nat,+pad: Nat,
    radix: {L.pow2(stride) == scale : Nat},center: {Nat.add(off,stride) == bias : Nat},
    align: {Nat.add(e,Nat.add(b,pad)) == Nat.add(Nat.add(Nat.add(a,pad),off),k) : Nat},
    divisor: {W.rank(base,den) == Nat.mul(W.rank(base,mb),L.pow2(k)) : Nat}) ->
    Ledger.Exact(Nat.mul(W.rank(base,ma),scale),W.rank(base,den),e,Nat.mul(W.rank(base,ma),L.pow2(a)),Nat.mul(W.rank(base,mb),L.pow2(b)),bias):
  +A = W.rank(base,ma)
  +B = W.rank(base,mb)
  +D = W.rank(base,den)
  +C = Nat.mul(A,L.pow2(a))
  +T = Nat.mul(B,L.pow2(b))
  %radix : Ledger.Exact(Nat.mul(A,_),D,e,C,T,bias)
  %Equal.sym(Nat,D,Nat.mul(B,L.pow2(k)),divisor) : Ledger.Exact(Nat.mul(A,L.pow2(stride)),_,e,C,T,bias)
  Ratio.ratio(A,B,a,b,k,e,stride,bias,off,pad,align,center)

def ready(+base: Nat,+half: Nat,+scale: Nat,+bias: Nat,+s: U32,+a: U32,+al: U32,+b: U32,+bl: U32,
    word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},+radix: {L.pow2(116n) == scale : Nat},
    center: {Nat.add(U32.to_nat(5119),116n) == bias : Nat},a_pos: N.lt(0n,W.rank(base,P.mantissa(a,al))),
    a_fit: N.lt(W.rank(base,P.mantissa(a,al)),L.pow2(53n)),
    a_rank: {U32.to_nat(P.exponent(a)) == Nat.add(U32.to_nat(Fields.biased(a)),U32.to_nat(4096)) : Nat},
    b_rank: {U32.to_nat(P.exponent(b)) == Nat.add(U32.to_nat(Fields.biased(b)),U32.to_nat(4096)) : Nat},
    +g: Nat,+native: {U32.to_nat(U32.sub(52,F.W2.msb(P.mantissa(b,bl)))) == g : Nat},
    divisor: {W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(P.mantissa(b,bl))),P.mantissa(b,bl))) == Nat.mul(W.rank(base,P.mantissa(b,bl)),L.pow2(g)) : Nat},
    lo: N.le(L.pow2(52n),W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(P.mantissa(b,bl))),P.mantissa(b,bl)))),
    hi: N.lt(W.rank(base,F.div.norm(U32.sub(52,F.W2.msb(P.mantissa(b,bl))),P.mantissa(b,bl))),L.pow2(53n)),
    exp: Exp.Exponent<P.exponent(a),P.exponent(b),U32.sub(52,F.W2.msb(P.mantissa(b,bl))),base>) ->
    Native.Input<base,s,F.div.k(s,P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl)),M.scaled_operand(base,a,al),M.scaled_operand(base,b,bl),bias>:
  Exp.Exponent{balance,room} = exp
  +a0 = U32.to_nat(Fields.biased(a))
  +b0 = U32.to_nat(Fields.biased(b))
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +ma = P.mantissa(a,al)
  +mb = P.mantissa(b,bl)
  +k = U32.sub(52,F.W2.msb(mb))
  +e = U32.to_nat(Exp.exponent(ea,eb,k))
  +align = exponent_shape(e,U32.to_nat(ea),U32.to_nat(eb),a0,b0,U32.to_nat(5119),U32.to_nat(k),g,U32.to_nat(4096),balance,a_rank,b_rank,native)
  +ratio = output_ratio(base,ma,mb,F.div.norm(k,mb),a0,b0,g,e,scale,bias,116n,U32.to_nat(5119),U32.to_nat(4096),radix,center,align,divisor)
  Native.exact(base,half,scale,ea,eb,k,s,ma,mb,M.scaled_operand(base,a,al),M.scaled_operand(base,b,bl),bias,word,halfword,radix,
    N.succ_le_of_lt(0n,W.rank(base,ma),a_pos),a_fit,lo,hi,room,ratio)

def from_normalized(+base: Nat,+half: Nat,+scale: Nat,+bias: Nat,+s: U32,+a: U32,+al: U32,+b: U32,+bl: U32,
    +word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},radix: {L.pow2(116n) == scale : Nat},
    center: {Nat.add(U32.to_nat(5119),116n) == bias : Nat},a_pos: N.lt(0n,W.rank(base,P.mantissa(a,al))),
    af: Operand.Finite<base,a,al>,bf: Operand.Finite<base,b,bl>,normalized: Norm.Normalized<base,P.mantissa(b,bl)>) ->
    Native.Input<base,s,F.div.k(s,P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl)),M.scaled_operand(base,a,al),M.scaled_operand(base,b,bl),bias>:
  Operand.Finite{_,a_fit,a_rank,a_low,a_high} = af
  Operand.Finite{_,_,b_rank,_,b_high} = bf
  Norm.Normalized{+g,+native,divisor,small,lo,hi} = normalized
  +ea = P.exponent(a)
  +eb = P.exponent(b)
  +k = U32.sub(52,F.W2.msb(P.mantissa(b,bl)))
  ready(base,half,scale,bias,s,a,al,b,bl,word,halfword,radix,center,a_pos,a_fit,a_rank,b_rank,g,native,divisor,lo,hi,
    Exp.exact(ea,eb,k,base,g,word,a_low,a_high,b_high,native,small))

def positive(+base: Nat,+h: U32,+l: U32,bp: N.lt(0n,base),zero: {Packed.zero(h,l) == False{} : Bool},
    fields: Fields.FieldProof<h,U32.is_lt(Fields.exponent(h),1)>) -> N.lt(0n,W.rank(base,P.mantissa(h,l))):
  Fields.FieldProof{_,_,select} = fields
  Packed.positive(U32.is_lt(Fields.exponent(h),1),h,l,base,bp,{==},select,zero)

type Prepared<-base: Nat,-s: U32,-a: U32,-al: U32,-b: U32,-bl: U32,-bias: Nat> is Type:
  Prepared{positive: N.lt(0n,M.scaled_operand(base,b,bl)),
    input: Native.Input<base,s,F.div.k(s,P.exponent(a),P.mantissa(a,al),P.exponent(b),P.mantissa(b,bl)),M.scaled_operand(base,a,al),M.scaled_operand(base,b,bl),bias>}

def from_fields(+base: Nat,+half: Nat,+scale: Nat,+bias: Nat,+s: U32,+a: U32,+al: U32,+b: U32,+bl: U32,
    +word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},radix: {L.pow2(116n) == scale : Nat},
    +bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    center: {Nat.add(U32.to_nat(5119),116n) == bias : Nat},
    az: {Packed.zero(a,al) == False{} : Bool},bz: {Packed.zero(b,bl) == False{} : Bool},
    af: Operand.Finite<base,a,al>,bf: Operand.Finite<base,b,bl>,left: Fields.FieldProof<a,U32.is_lt(Fields.exponent(a),1)>,
    right: Fields.FieldProof<b,U32.is_lt(Fields.exponent(b),1)>) -> Prepared<base,s,a,al,b,bl,bias>:
  Fields.FieldProof{high,_,select} = right
  +at = positive(base,a,al,bp,az,left)
  +bt = Packed.positive(U32.is_lt(Fields.exponent(b),1),b,bl,base,bp,{==},select,bz)
  +n = U32.to_nat(Fields.biased(b))
  +den = Large.product_positive(W.rank(base,P.mantissa(b,bl)),L.pow2(n),bt,Field.pow2_pos(n))
  Prepared{den,from_normalized(base,half,scale,bias,s,a,al,b,bl,word,halfword,radix,center,at,af,bf,
    Norm.exact(base,Fields.high(b),bl,word,two,three,bp,high,bt))}

def exact(+base: Nat,+half: Nat,+scale: Nat,+bias: Nat,+s: U32,+a: U32,+al: U32,+b: U32,+bl: U32,
    +word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},radix: {L.pow2(116n) == scale : Nat},
    bp: N.lt(0n,base),two: {L.pow2(64n) == Wide.square(base) : Nat},three: {L.pow2(96n) == Wide.cube(base) : Nat},
    center: {Nat.add(U32.to_nat(5119),116n) == bias : Nat},+af: {U32.is_eq(Fields.exponent(a),2047) == False{} : Bool},
    +bf: {U32.is_eq(Fields.exponent(b),2047) == False{} : Bool},az: {Packed.zero(a,al) == False{} : Bool},bz: {Packed.zero(b,bl) == False{} : Bool}) ->
    Prepared<base,s,a,al,b,bl,bias>:
  from_fields(base,half,scale,bias,s,a,al,b,bl,word,halfword,radix,bp,two,three,center,az,bz,
    Operand.exact(base,a,al,word,af),Operand.exact(base,b,bl,word,bf),Fields.exact(a,af),Fields.exact(b,bf))
