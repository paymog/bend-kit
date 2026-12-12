import Base
import ./f64.bend as F
import ./sqrt-input-proof.bend as Input
import ./sqrt-layout-proof.bend as Layout
import ./sqrt-launch-proof.bend as Launch
import ./sqrt-loop-result-proof.bend as Loop
import ./sqrt-radicand-proof.bend as Rad
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-coordinate-proof.bend as Coordinate
import ./sqrt-exponent-bits-proof.bend as Bits
import ./sqrt-exponent-range-proof.bend as Exponent
import ./sqrt-pack-range-proof.bend as Pack
import ./sqrt-round-model.bend as Model
import ./sqrt-dispatch-proof.bend as Dispatch
import ./decimal-nearest-proof.bend as W
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-cache-product-interval-proof.bend as Order
import ./decimal-fast-floor-proof.bend as Strict
import ./mul-unpack-proof.bend as Parts
import ./mul-round-model.bend as FieldsModel
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def e(+h: U32,+l: U32) -> U32: Rad.exponent(Input.adjusted(h,l))

def be(+h: U32,+l: U32) -> Nat: Pack.exponent(e(h,l))

def sig_call(+h: U32,+l: U32) -> F.F64: F.sqrt.sig(Input.adjusted(h,l),Input.significand(h,l))

type SqrtInput<-base: Nat,-bias: Nat,-h: U32,-l: U32> is Data:
  SqrtInput{+n: Nat,loop: Loop.Projected<base,e(h,l),n,Dispatch.norm(h,l)>,
    low: N.le(Root.square(Nat.double(L.pow2(52n))),n),high: N.lt(n,Root.square(Nat.double(L.pow2(53n)))),
    chart: {Nat.mul(n,L.pow2(Nat.double(be(h,l)))) == Model.coordinate(base,bias,h,l) : Nat},packing: Pack.Normal<base,e(h,l)>}

def supply(+base: Nat,+bias: Nat,+h: U32,+l: U32,+n: Nat,lo_square: {Root.square(Nat.double(L.pow2(52n))) == L.pow2(106n) : Nat},
    hi_square: {Root.square(Nat.double(L.pow2(53n))) == L.pow2(108n) : Nat},bounds: N.le(L.pow2(106n),n) & N.lt(n,L.pow2(108n)),
    chart: {Nat.mul(n,L.pow2(Nat.double(be(h,l)))) == Model.coordinate(base,bias,h,l) : Nat},packing: Pack.Normal<base,e(h,l)>,
    loop: Loop.Projected<base,e(h,l),n,sig_call(h,l)>) -> SqrtInput<base,bias,h,l>:
  (lo,hi) = bounds
  +left = Root.square(Nat.double(L.pow2(52n)))
  +right = Root.square(Nat.double(L.pow2(53n)))
  SqrtInput{n,Launch.reindex(base,e(h,l),n,sig_call(h,l),Dispatch.norm(h,l),{==},loop),
    Order.le_left_at(left,L.pow2(106n),n,lo_square,lo),Strict.lt_right_at(n,L.pow2(108n),right,Equal.sym(Nat,right,L.pow2(108n),hi_square),hi),chart,packing}

def from_pack(+base: Nat,+bias: Nat,+h: U32,+l: U32,+amount: Nat,+bit: Bool,
    norm_scale: {W.rank(base,Input.significand(h,l)) == Nat.mul(W.rank(base,Parts.mantissa(h,l)),L.pow2(amount)) : Nat},
    norm_exp: {Nat.add(U32.to_nat(Input.adjusted(h,l)),amount) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    half: {Nat.add(Nat.double(U32.to_nat(e(h,l))),L.scale(bit,1n)) == Nat.add(U32.to_nat(Input.adjusted(h,l)),U32.to_nat(5119)) : Nat},
    constants: {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(bias,Nat.double(U32.to_nat(4096))) : Nat},
    bands: N.le(L.pow2(106n),Launch.input(base,Input.significand(h,l),bit)) & N.lt(Launch.input(base,Input.significand(h,l),bit),L.pow2(108n)),
    loop: Loop.Projected<base,e(h,l),Launch.input(base,Input.significand(h,l),bit),sig_call(h,l)>,packing: Pack.Normal<base,e(h,l)>) -> SqrtInput<base,bias,h,l>:
  Pack.Normal{+ledger,headroom,lp,hp} = packing
  +adj = U32.to_nat(Input.adjusted(h,l))
  +m = FieldsModel.mantissa(base,h,l)
  +x = W.rank(base,Input.significand(h,l))
  +j = Launch.distance(bit)
  +p = L.scale(bit,1n)
  +in_exp = U32.to_nat(Fields.biased(h))
  +out_exp = be(h,l)
  +n = Launch.input(base,Input.significand(h,l),bit)
  +bias0 = U32.to_nat(4096)
  +offset = U32.to_nat(5119)
  +wire = Coordinate.strip(out_exp,bias0,p,U32.to_nat(e(h,l)),adj,offset,ledger,half)
  +index = Coordinate.index(amount,j,p,54n,out_exp,bias0,adj,in_exp,offset,bias,{==},wire,norm_exp,constants)
  +proof = Coordinate.value(m,n,x,amount,j,out_exp,in_exp,bias,norm_scale,{==},index)
  supply(base,bias,h,l,n,Layout.square_power(52n,106n,{==}),Layout.square_power(53n,108n,{==}),bands,proof,Pack.Normal{ledger,headroom,lp,hp},loop)

def from_exponent(+base: Nat,+bias: Nat,+h: U32,+l: U32,+amount: Nat,+bit: Bool,+word: {L.pow2(32n) == base : Nat},
    norm_scale: {W.rank(base,Input.significand(h,l)) == Nat.mul(W.rank(base,Parts.mantissa(h,l)),L.pow2(amount)) : Nat},
    norm_exp: {Nat.add(U32.to_nat(Input.adjusted(h,l)),amount) == Nat.add(U32.to_nat(Fields.biased(h)),U32.to_nat(4096)) : Nat},
    constants: {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(bias,Nat.double(U32.to_nat(4096))) : Nat},
    bands: N.le(L.pow2(106n),Launch.input(base,Input.significand(h,l),bit)) & N.lt(Launch.input(base,Input.significand(h,l),bit),L.pow2(108n)),
    loop: Loop.Projected<base,e(h,l),Launch.input(base,Input.significand(h,l),bit),sig_call(h,l)>,range: Exponent.Exponent<Input.adjusted(h,l),bit>) -> SqrtInput<base,bias,h,l>:
  Exponent.Exponent{half,min,max} = range
  +a = U32.to_nat(Rad.exponent(Input.adjusted(h,l)))
  +b = U32.to_nat(e(h,l))
  +r = L.scale(bit,1n)
  +sum = Nat.add(U32.to_nat(Input.adjusted(h,l)),U32.to_nat(5119))
  +eq = Equal.cong(U32,Nat,U32.to_nat,Rad.exponent(Input.adjusted(h,l)),e(h,l),{==})
  +native = Equal.trans(Nat,Nat.add(Nat.double(b),r),Nat.add(Nat.double(a),r),sum,
    Equal.cong(Nat,Nat,z => Nat.add(Nat.double(z),r),b,a,Equal.sym(Nat,a,b,eq)),half)
  from_pack(base,bias,h,l,amount,bit,norm_scale,norm_exp,native,constants,bands,loop,
    Pack.exact(base,e(h,l),word,Order.le_right_at(U32.to_nat(4582),a,b,eq,min),
      Mid.lt_left(b,a,U32.to_nat(5631),Equal.sym(Nat,a,b,eq),max)))

def window_at(+src: Nat,+dst: Nat,+eq: {src == dst : Nat},bounds: N.le(L.pow2(106n),src) & N.lt(src,L.pow2(108n))) ->
    N.le(L.pow2(106n),dst) & N.lt(dst,L.pow2(108n)):
  (a,b) = bounds
  (Order.le_right_at(L.pow2(106n),src,dst,eq,a),Mid.lt_left(dst,src,L.pow2(108n),Equal.sym(Nat,src,dst,eq),b))

def from_parity(+base: Nat,+half: Nat,+bias: Nat,+h: U32,+l: U32,layout: Launch.Layout<base,half>,
    constants: {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(bias,Nat.double(U32.to_nat(4096))) : Nat},
    input: Input.Normalized<base,h,l>,parity: Bits.Parity<Input.adjusted(h,l)>) -> SqrtInput<base,bias,h,l>:
  Launch.Layout{+word,halfword,bp,two,three,wide,stream,sp,room} = layout
  Input.Normalized{amount,scale,low,+high,exp,min,max} = input
  Bits.Parity{bit,+flag} = parity
  +z = Input.adjusted(h,l)
  +v = Input.significand(h,l)
  +n = W.rank(base,v)
  bands = window_at(Nat.mul(n,L.pow2(Launch.distance(bit))),Launch.input(base,v,bit),{==},Launch.window(bit,n,low,high))
  from_exponent(base,bias,h,l,amount,bit,word,scale,exp,constants,bands,
    Launch.shifted_word(base,half,z,v,bit,Launch.Layout{word,halfword,bp,two,three,wide,stream,sp,room},Launch.span(bit,z,flag),high),
    Exponent.exact(base,z,bit,word,flag,min,max))

def from_layout(+base: Nat,+half: Nat,+bias: Nat,+h: U32,+l: U32,layout: Launch.Layout<base,half>,
    constants: {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(bias,Nat.double(U32.to_nat(4096))) : Nat},
    fin: {FieldsModel.exponent_all(h) == False{} : Bool},zero: {Packed.zero(h,l) == False{} : Bool}) -> SqrtInput<base,bias,h,l>:
  Launch.Layout{+word,halfword,+bp,+two,+three,wide,stream,sp,room} = layout
  from_parity(base,half,bias,h,l,Launch.Layout{word,halfword,bp,two,three,wide,stream,sp,room},constants,
    Input.exact(base,h,l,word,two,three,bp,fin,zero),Bits.exact(Input.adjusted(h,l)))
