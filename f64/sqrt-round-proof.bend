import Base
import ./f64.bend as F
import ./sqrt-round-model.bend as Model
import ./sqrt-dispatch-proof.bend as Dispatch
import ./sqrt-setup-proof.bend as Setup
import ./sqrt-layout-proof.bend as Layout
import ./sqrt-finish-proof.bend as Pack
import ./sqrt-native-finish-proof.bend as Finish
import ./sqrt-loop-result-proof.bend as Loop
import ./sqrt-cell-route-proof.bend as Cell
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-restoring-math-proof.bend as Root
import ./sqrt-pack-range-proof.bend as Exponent
import ./mul-round-radix-proof.bend as Radix
import ./mul-exponent-proof.bend as MulExp
import ./round-adjust-compose-proof.bend as Constants
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-fast-floor-proof.bend as Strict
import ./decimal-cache-product-interval-proof.bend as Order
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def pow_step(+k: Nat) -> {L.pow2(1n+k) == Nat.double(L.pow2(k)) : Nat}: {==}

def finish_layout(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},
    +limb_pow: {L.pow2(21n) == limb : Nat},lo_pow: {L.pow2(52n) == lo : Nat}) -> Pack.Layout<base,half,limb,lo>:
  +limb_rank = Equal.trans(Nat,U32.to_nat(2097152),L.pow2(21n),limb,Constants.upper_word_pow(),limb_pow)
  +hidden_rank = Equal.trans(Nat,U32.to_nat(1048576),U32.to_nat(U32.shln(1,20n)),L.pow2(20n),
    Equal.cong(U32,Nat,U32.to_nat,1048576,U32.shln(1,20n),{==}),Field.shln_one_nat(20n,{==}))
  +exp_cut = Equal.trans(Nat,U32.to_nat(2048),U32.to_nat(U32.shln(1,11n)),L.pow2(11n),
    Equal.cong(U32,Nat,U32.to_nat,2048,U32.shln(1,11n),{==}),Field.shln_one_nat(11n,{==}))
  +a = L.pow2(20n)
  +raw = Nat.mul(a,base)
  +b = L.pow2(21n)
  +exp_room = Order.le_right_at(U32.to_nat(2047),U32.to_nat(2048),L.pow2(11n),exp_cut,MulExp.literal_le(2047,2048,{==}))
  +proof = Radix.product_power(20n,32n,52n,a,base,{==},{==},word)
  +hidden = Equal.trans(Nat,raw,L.pow2(52n),lo,Equal.sym(Nat,L.pow2(52n),raw,proof),lo_pow)
  +limb_double = Equal.trans(Nat,limb,b,Nat.double(a),Equal.sym(Nat,b,limb,limb_pow),pow_step(20n))
  +spread = Equal.trans(Nat,Nat.mul(limb,base),Nat.mul(Nat.double(a),base),Nat.double(lo),
    Equal.cong(Nat,Nat,z => Nat.mul(z,base),limb,Nat.double(a),limb_double),
    Equal.trans(Nat,Nat.mul(Nat.double(a),base),Nat.double(raw),Nat.double(lo),N.double_mul_sym(a,base),Equal.cong(Nat,Nat,Nat.double,raw,lo,hidden)))
  +factor = Equal.trans(Nat,Nat.mul(L.pow2(31n),L.pow2(1n)),L.pow2(32n),base,Pow.split_power(31n,1n,32n,{==}),word)
  +room = Strict.lt_right_at(limb,L.pow2(32n),base,word,Mid.lt_left(limb,b,L.pow2(32n),Equal.sym(Nat,b,limb,limb_pow),Field.pow2_lt(21n,32n,{==})))
  Pack.Layout{word,factor,Radix.half_native(half,base,halfword,word),limb_rank,limb_double,hidden_rank,hidden,spread,room,
    Strict.lt_right_at(0n,L.pow2(32n),base,word,Field.pow2_pos(32n)),exp_room}

def native(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+bias: Nat,+h: U32,+l: U32,
    +lo_pow: {L.pow2(52n) == lo : Nat},full_pow: {L.pow2(53n) == Nat.mul(limb,base) : Nat},layout: Pack.Layout<base,half,limb,lo>,
    ready: Setup.SqrtInput<base,bias,h,l>) -> Model.Positive(base,Model.coordinate(base,bias,h,l),Dispatch.norm(h,l)):
  Setup.SqrtInput{n,loop,lower,upper,chart,exponent} = ready
  Loop.Projected{rem,root,ledger,fit,step} = loop
  +e = Setup.e(h,l)
  +x = Model.coordinate(base,bias,h,l)
  +lo_square = Root.square(Nat.double(lo))
  +hi_square = Root.square(Nat.double(Nat.mul(limb,base)))
  +use_lo = Order.le_left_at(lo_square,Root.square(Nat.double(L.pow2(52n))),n,
    Equal.cong(Nat,Nat,k => Root.square(Nat.double(k)),lo,L.pow2(52n),Equal.sym(Nat,L.pow2(52n),lo,lo_pow)),lower)
  +use_hi = Strict.lt_right_at(n,Root.square(Nat.double(L.pow2(53n))),hi_square,
    Equal.cong(Nat,Nat,k => Root.square(Nat.double(k)),L.pow2(53n),Nat.mul(limb,base),full_pow),upper)
  +lo_pos = Strict.lt_right_at(0n,L.pow2(52n),lo,lo_pow,Field.pow2_pos(52n))
  +lo_even = Equal.trans(Bool,Mid.even(lo),Mid.even(Nat.double(L.pow2(51n))),True{},
    Equal.cong(Nat,Bool,k => Mid.even(k),lo,Nat.double(L.pow2(51n)),Equal.trans(Nat,lo,L.pow2(52n),Nat.double(L.pow2(51n)),
      Equal.sym(Nat,L.pow2(52n),lo,lo_pow),pow_step(51n))),Cell.even_double(L.pow2(51n)))
  +scale = L.pow2(Nat.double(Exponent.exponent(e)))
  +arith = Equal.trans(Nat,Nat.mul(n,scale),Nat.mul(n,L.pow2(Nat.double(Setup.be(h,l)))),x,
    Equal.cong(Nat,Nat,k => Nat.mul(n,L.pow2(Nat.double(k))),Exponent.exponent(e),Setup.be(h,l),{==}),chart)
  Finish.lower_cast(base,x,Dispatch.norm(h,l),F.sqrt.finish(e,rem,root),step,
    Finish.exact(base,half,limb,e,lo,x,n,rem,root,lo_pos,lo_even,arith,use_lo,use_hi,ledger,fit,layout,exponent))

def bits(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+bias: Nat,+h: U32,+l: U32,+word: {L.pow2(32n) == base : Nat},+halfword: {L.pow2(31n) == half : Nat},
    +limb_pow: {L.pow2(21n) == limb : Nat},+lo_pow: {L.pow2(52n) == lo : Nat},
    +constants: {Nat.add(U32.to_nat(4096),Nat.add(U32.to_nat(5119),54n)) == Nat.add(bias,Nat.double(U32.to_nat(4096))) : Nat}) ->
    Model.Correct_at(base,bias,F.F64{h,l},F.F64.sqrt(F.F64{h,l})):
  +full_pow = Radix.product_power(21n,32n,53n,limb,base,{==},limb_pow,word)
  Dispatch.exact(base,bias,h,l,fin => nz =>
    native(base,half,limb,lo,bias,h,l,lo_pow,full_pow,finish_layout(base,half,limb,lo,word,halfword,limb_pow,lo_pow),
      Setup.from_layout(base,half,bias,h,l,Layout.exact(base,half,word,halfword),constants,fin,nz)))

def exact(a: F.F64) -> Model.Correct_at(L.pow2(32n),1077n,a,F.F64.sqrt(a)):
  match a:
    case F.F64{h,l}:
      bits(L.pow2(32n),L.pow2(31n),L.pow2(21n),L.pow2(52n),1077n,h,l,{==},{==},{==},{==},Layout.constants(L.pow2(32n),{==}))
