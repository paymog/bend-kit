import Base
import ./f64.bend as F
import ./mul-round-model.bend as M
import ./mul-operand-proof.bend as Operand
import ./mul-product-proof.bend as Product
import ./mul-native-ratio-proof.bend as Ratio
import ./mul-exponent-proof.bend as Exp
import ./mul-unpack-proof.bend as Parts
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-add-proof.bend as Add
import ./decimal-mul-word-proof.bend as Mul
import ./decimal-quotient-word-proof.bend as W
import ./decimal-nearest-proof.bend as W2
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-large-shift-proof.bend as Large
import ./decimal-retained-proof.bend as Scale
import ./decimal-fast-floor-proof.bend as Cast
import ./decimal-reader-left-wide-proof.bend as Wide
import ./round-forward-ledger-proof.bend as Ledger
import ./round-forward-left-proof.bend as Left
import ./round-forward-normalize-proof.bend as Norm
import ./decimal-reader-word-band-proof.bend as Band
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def positive_at(+base: Nat,+a: U32,+b: U32,bp: N.lt(0n,base),nonzero: {F.W2.nz(F.W2{a,b}) == True{} : Bool}) ->
    N.lt(0n,W2.rank(base,F.W2{a,b})):
  +w : F.W2 = F.W2{a,b}
  +lt = Nat.is_lt(0n,W2.rank(base,w))
  +test = F.W2.nz(w)
  +same = Large.sticky_at(U32.is_zero(a),U32.is_zero(b),U32.to_nat(a),U32.to_nat(b),base,L.u32_is_eq_nat(a,0),L.u32_is_eq_nat(b,0),bp)
  Equal.trans(Bool,lt,test,True{},Equal.sym(Bool,test,lt,same),nonzero)

def positive(+base: Nat,+h: U32,+l: U32,bp: N.lt(0n,base),zero: {Packed.zero(h,l) == False{} : Bool},
    nz: {F.W2.nz(Parts.mantissa(h,l)) == Bool.not(Packed.zero(h,l)) : Bool}) -> N.lt(0n,W2.rank(base,Parts.mantissa(h,l))):
  +a = Fields.high(h)
  positive_at(base,a,l,bp,Equal.trans(Bool,F.W2.nz(Parts.mantissa(h,l)),Bool.not(Packed.zero(h,l)),True{},nz,
    Equal.cong(Bool,Bool,Bool.not,Packed.zero(h,l),False{},zero)))

def upper(+a: Nat,+b: Nat,+p: Nat,+q: Nat,+k: Nat,+lim: Nat,
    aa: N.lt(a,L.pow2(p)),bb: N.lt(b,L.pow2(p)),mul: {Nat.add(p,p) == q : Nat},span: {Nat.add(q,k) == lim : Nat}) -> N.lt(Nat.mul(Nat.mul(a,b),L.pow2(k)),L.pow2(lim)):
  +cap = L.pow2(p)
  +r = Nat.mul(a,b)
  +l = L.pow2(q)
  +s = L.pow2(k)
  +fit = Cast.lt_right_at(r,Nat.mul(cap,cap),l,Pow.split_power(p,p,q,mul),Mul.product_fit(a,b,cap,aa,bb))
  Cast.lt_right_at(Nat.mul(r,s),Nat.mul(l,s),L.pow2(lim),Pow.split_power(q,k,lim,span),Scale.scale_strict(r,l,s,Field.pow2_pos(k),fit))

def exp_room(+base: Nat,+a: U32,+b: U32,+e: Nat,word: {L.pow2(32n) == base : Nat},
    ae: N.le(U32.to_nat(a),U32.to_nat(6142)),be: N.le(U32.to_nat(b),U32.to_nat(6142)),
    sum: {Nat.add(e,U32.to_nat(5119)) == Nat.add(U32.to_nat(a),U32.to_nat(b)) : Nat}) -> N.lt(1n+Nat.add(e,127n),base):
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(5119)
  +limit = Nat.add(U32.to_nat(6142),U32.to_nat(6142))
  +lo : N.le(128n,z) = (%L.u32_is_le_nat(128,5119) : {_ == True{} : Bool}; {==})
  +s : N.le(Nat.add(e,128n),Nat.add(x,y)) = (%sum : N.le(Nat.add(e,128n),_); N.add_le_add_left(128n,z,e,lo))
  +advance = Equal.trans(Nat,1n+Nat.add(e,127n),Nat.add(Nat.add(e,1n),127n),Nat.add(e,128n),
    Equal.cong(Nat,Nat,t => Nat.add(t,127n),1n+e,Nat.add(e,1n),N.add_comm(1n,e)),N.add_assoc(e,1n,127n))
  %Equal.sym(Nat,1n+Nat.add(e,127n),Nat.add(e,128n),advance) : N.lt(_,base)
  N.lt_of_le_of_lt(Nat.add(e,128n),limit,base,N.le_trans(Nat.add(e,128n),Nat.add(x,y),limit,s,Exp.sum_upper(x,y,ae,be)),Exp.pow_room(base,word))

def minimum_room(+base: Nat,word: {L.pow2(32n) == base : Nat}) -> N.lt(1n+U32.to_nat(4097),base):
  +m = U32.to_nat(6142)
  +v = Nat.add(m,m)
  +lt : N.lt(U32.to_nat(4098),m) = (%L.u32_is_lt_nat(4098,6142) : {_ == True{} : Bool}; {==})
  N.lt_trans(1n+U32.to_nat(4097),v,base,N.lt_of_lt_of_le(1n+U32.to_nat(4097),m,v,lt,N.le_add_right(m,m)),Exp.pow_room(base,word))

def raw(+base: Nat,+half: Nat,+lim: Nat,+limit: Nat,+s: U32,+a: U32,+al: U32,+b: U32,+bl: U32,+bias: Nat,+gap: Nat,
    +radix: Add.Radix<half,base>,range: Left.Range<base,limit>,
    +word: {L.pow2(32n) == base : Nat},+square: {L.pow2(64n) == Nat.mul(base,base) : Nat},+cube: {L.pow2(96n) == Nat.mul(Nat.mul(base,base),base) : Nat},
    +cap: {L.pow2(128n) == Product.capacity(base) : Nat},lim117: {L.pow2(117n) == lim : Nat},lim_eq: {lim == Nat.mul(limit,Wide.cube(base)) : Nat},+bp: N.lt(0n,base),
    stitch: {Nat.add(Nat.add(U32.to_nat(1075),U32.to_nat(1075)),Nat.add(U32.to_nat(4096),U32.to_nat(4096))) == Nat.add(gap,U32.to_nat(5119)) : Nat},
    place: {Nat.add(gap,12n) == bias : Nat},az: {Packed.zero(a,al) == False{} : Bool},bz: {Packed.zero(b,bl) == False{} : Bool},
    +left: Operand.Finite<base,a,al>,+right: Operand.Finite<base,b,bl>) ->
    Ledger.Normalized<base,lim,s,F.under(s,Ratio.exp(a,b),Ratio.raw(a,al,b,bl),False{}),M.numerator_at(base,a,al,b,bl),M.denominator(a,b),bias>:
  Operand.Finite{za,+ra,ea,alo,+ahi} = left
  Operand.Finite{zb,+rb,eb,blo,+bhi} = right
  +A = Parts.mantissa(a,al)
  +B = Parts.mantissa(b,bl)
  +u = W2.rank(base,A)
  +v = W2.rank(base,B)
  +e = Ratio.exp(a,b)
  +w = Ratio.raw(a,al,b,bl)
  +m = W.rank(w,base)
  +power = L.pow2(12n)
  +exact = Product.native(half,base,A,B,radix,ra,rb,cap)
  +room = exp_room(base,Parts.exponent(a),Parts.exponent(b),U32.to_nat(e),word,ahi,bhi,Exp.exact(base,Parts.exponent(a),Parts.exponent(b),word,alo,ahi,blo,bhi))
  +fit = upper(u,v,53n,106n,12n,118n,ra,rb,{==},{==})
  +left_pos = positive(base,a,al,bp,az,za)
  +right_pos = positive(base,b,bl,bp,bz,zb)
  +pos : N.lt(0n,m) = (%Equal.sym(Nat,m,Nat.mul(Nat.mul(u,v),power),exact) : N.lt(0n,_);
    Large.product_positive(Nat.mul(u,v),power,Large.product_positive(u,v,left_pos,right_pos),Field.pow2_pos(12n)))
  +cross = Ratio.ratio(half,base,a,al,b,bl,bias,gap,radix,word,cap,stitch,place,left,right)
  +C = M.numerator_at(base,a,al,b,bl)
  +D = M.denominator(a,b)
  +ratio : Ledger.Exact(m,1n,U32.to_nat(e),C,D,bias) = (%Equal.sym(Nat,Nat.mul(1n,L.pow2(bias)),L.pow2(bias),N.one_mul(L.pow2(bias))) :
    {Nat.mul(Nat.mul(m,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,_) : Nat}; cross)
  Norm.at(U32.is_lt(e,4097),base,lim,limit,s,e,w,C,D,bias,lim117,range,word,square,cube,bp,lim_eq,room,minimum_room(base,word),
    (%Equal.sym(Nat,m,Nat.mul(Nat.mul(u,v),power),exact) : N.lt(_,L.pow2(118n)); fit),pos,{==},ratio,Band.exact(base,w,word,square,cube))
