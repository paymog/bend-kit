import Base
import ./f64.bend as F
import ./div-round-proof.bend as Round
import ./div-round-route-proof.bend as Route
import ./div-round-model.bend as M
import ./mul-round-radix-proof.bend as Radix
import ./round-forward-pack-proof.bend as Pack
import ./mul-round-plan-proof.bend as Plan
import ./mul-round-constants-proof.bend as Known
import ./decimal-reader-left-wide-proof.bend as Wide
import ./decimal-cache-seed-proof.bend as Seed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def format(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    layout: Radix.Layout<base,radix,half,limb,cap>,half_power: {L.pow2(31n) == half : Nat},
    plan: Pack.Plan<base,half,radix,limb,cap,bias,mid,64n,63n,zp,coef,op>) -> Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>:
  Radix.Layout{+word,_,_,_,_,_,_,_,_,_,range,_,_,_,cap_power,_} = layout
  Route.Format{plan,range,cap_power,
    Radix.product_power(31n,32n,63n,half,base,{==},half_power,word),Round.floor_room(base,word)}

def inputs(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+scale: Nat,
    layout: Radix.Layout<base,radix,half,limb,cap>,half_power: {L.pow2(31n) == half : Nat},power: {L.pow2(116n) == scale : Nat}) ->
    Round.Inputs<base,half,scale,U32.to_nat(5235)>:
  Radix.Layout{+word,_,_,block,cube,bp,_,_,_,_,_,_,_,_,_,_} = layout
  +two = Equal.trans(Nat,L.pow2(64n),Nat.mul(base,base),Wide.square(base),block,{==})
  Round.Inputs{word,half_power,power,bp,two,cube,Known.add_known(5119,116,5235,base,word,{==},{==},{==})}

def pack(+base: Nat,+half: Nat,+radix: Nat,+limb: Nat,+cap: Nat,+scale: Nat,+bias: Nat,+mid: Nat,+zp: Nat,+coef: Nat,+op: Nat,
    a: F.F64,b: F.F64,inps: Round.Inputs<base,half,scale,bias>,fmt: Route.Format<base,half,radix,limb,cap,bias,mid,zp,coef,op>) ->
    M.Correct_at(base,zp,coef,op,radix,a,b,F.F64.div(a,b)):
  match a b:
    case F.F64{+ah,+al} F.F64{+bh,+bl}: Round.exact(base,half,radix,limb,cap,scale,bias,mid,zp,coef,op,ah,al,bh,bl,inps,fmt)

def theorem(a: F.F64,b: F.F64) -> M.Correct_at(L.pow2(32n),1075n,Nat.sub(L.pow2(54n),1n),970n,L.pow2(16n),a,b,F.F64.div(a,b)):
  +half = U32.to_nat(2147483648)
  +h = Equal.sym(Nat,half,L.pow2(31n),Seed.zero_hi())
  +base = L.pow2(32n)
  +radix = L.pow2(16n)
  +limb = L.pow2(21n)
  +cap = L.pow2(117n)
  +scale = L.pow2(116n)
  +bias = U32.to_nat(5235)
  +mid = U32.to_nat(4160)
  +layout = Radix.native()
  +coef = Nat.sub(L.pow2(54n),1n)
  +fmt = format(base,half,radix,limb,cap,bias,mid,1075n,coef,970n,layout,h,Plan.native())
  +native_inputs = inputs(base,half,radix,limb,cap,scale,layout,h,{==})
  pack(base,half,radix,limb,cap,scale,bias,mid,1075n,coef,970n,a,b,native_inputs,fmt)
