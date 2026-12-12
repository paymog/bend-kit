import Base
import ./f64.bend as F
import ./sqrt-finish-proof.bend as Native
import ./sqrt-finish-fields-proof.bend as Fields
import ./sqrt-finish-round-proof.bend as Round
import ./sqrt-finish-bits-proof.bend as Bits
import ./sqrt-root-range-proof.bend as Range
import ./sqrt-cell-route-proof.bend as Cell
import ./sqrt-packed-result-proof.bend as Result
import ./mul-round-model.bend as ModelFields
import ./decimal-printer-packed-proof.bend as ModelBits
import ./sqrt-pack-range-proof.bend as Pack
import ./sqrt-round-model.bend as Model
import ./sqrt-midpoint-proof.bend as Mid
import ./sqrt-restoring-math-proof.bend as Root
import ./decimal-nearest-proof.bend as W
import ./decimal-cache-product-interval-proof.bend as Order
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def lower_cast(+base: Nat,+x: Nat,+raw: F.F64,+out: F.F64,e: {raw == out : F.F64},p: Model.Positive(base,x,out)) -> Model.Positive(base,x,raw):
  %Equal.sym(F.F64,raw,out,e) : Model.Positive(base,x,_)
  p

def packed(+base: Nat,+x: Nat,+out: F.F64,+b: Nat,+m: Nat,+lo: Nat,+edge: Bool,+even: Bool,
    +parity: {Mid.even(m) == even : Bool},+test: {Nat.is_eq(m,lo) == edge : Bool},hi: N.lt(b,U32.to_nat(2047)),
    fields: Fields.Normal<base,out,b,m,lo>,window: Cell.SqrtWindow(edge,m,b,x,even)) -> Model.Positive(base,x,out):
  Fields.Normal{h,l,bits,sign,exp,above,_,coeff,odd,empty} = fields
  (lower,upper) = window
  +flag = Equal.trans(Bool,ModelFields.empty_fraction(h,l),Nat.is_eq(m,lo),edge,empty,test)
  +par = Equal.trans(Bool,ModelBits.parity(l),Mid.even(m),even,odd,parity)
  lower_cast(base,x,out,F.F64{h,l},bits,Result.exact(base,x,h,l,m,b,even,edge,sign,exp,coeff,par,flag,above,hi,lower,upper))

def finish_cell(+base: Nat,+out: F.F64,+b: Nat,+x: Nat,+n: Nat,+k: Nat,+lo: Nat,+hi: Nat,+pos: N.lt(0n,lo),
    even: {Mid.even(lo) == True{} : Bool},ceiling: N.lt(1n+b,U32.to_nat(2047)),
    chart: {Nat.mul(n,L.pow2(Nat.double(b))) == x : Nat},low: N.le(Root.square(Nat.double(lo)),n),high: N.lt(n,Root.square(Nat.double(hi))),
    midpoint: Mid.Uniform<n,k>,native: Native.PackedRoot<base,out,b,lo,hi,k>) -> Model.Positive(base,x,out):
  match native:
    case Native.KeptRoot{_,fields}:
      +edge = Nat.is_eq(k,lo)
      +upper = N.lt_of_le_of_lt(b,1n+b,U32.to_nat(2047),N.le_succ(b),ceiling)
      packed(base,x,out,b,k,lo,edge,Mid.even(k),{==},{==},upper,fields,
        Cell.kept(edge,k,b,x,n,lo,chart,test => N.eq_of_is_eq(k,lo,test),pos,low,midpoint))
    case Native.CarriedRoot{end,+size,fields}:
      +at_hi = Equal.trans(Nat,k,hi,Nat.double(lo),end,size)
      packed(base,x,out,1n+b,lo,lo,True{},True{},even,N.is_eq_refl(lo),ceiling,fields,
        Cell.carried(lo,b,x,n,k,hi,chart,at_hi,size,high,midpoint))

def from_finished(+base: Nat,+out: F.F64,+b: Nat,+x: Nat,+n: Nat,+m: Nat,+q: Nat,+r: Nat,+lo: Nat,+hi: Nat,+pos: N.lt(0n,lo),
    even: {Mid.even(lo) == True{} : Bool},ceiling: N.lt(1n+b,U32.to_nat(2047)),chart: {Nat.mul(n,L.pow2(Nat.double(b))) == x : Nat},
    +lo_m: N.le(lo,m),low: N.le(Root.square(Nat.double(lo)),n),high: N.lt(n,Root.square(Nat.double(hi))),
    ledger: {Nat.add(Root.square(q),r) == n : Nat},fit: N.lt(r,Root.trial(q)),native: Native.FinishedRoot<base,out,b,lo,hi,m,q,r>) -> Model.Positive(base,x,out):
  Native.FinishedRoot{guard,split,packed_root} = native
  +mp = N.lt_of_lt_of_le(0n,lo,m,pos,lo_m)
  +midpoint = Result.uniform(guard,m,n,q,r,mp,split,ledger,fit)
  finish_cell(base,out,b,x,n,Mid.choose(guard,r,m),lo,hi,pos,even,ceiling,chart,low,high,midpoint,packed_root)

def from_range(+base: Nat,+half: Nat,+limb: Nat,+e: U32,+lo: Nat,+b: Nat,+x: Nat,+n: Nat,+v: F.W2,+h: U32,+l: U32,
    +pos: N.lt(0n,lo),even: {Mid.even(lo) == True{} : Bool},chart: {Nat.mul(n,L.pow2(Nat.double(b))) == x : Nat},
    +low: N.le(Root.square(Nat.double(lo)),n),+high: N.lt(n,Root.square(Nat.double(Nat.mul(limb,base)))),
    +ledger: {Nat.add(Root.square(W.rank(base,F.W2{h,l})),W.rank(base,v)) == n : Nat},+fit: N.lt(W.rank(base,v),Root.trial(W.rank(base,F.W2{h,l}))),
    +layout: Native.Layout<base,half,limb,lo>,exp: Native.Exponent<e,b>,guard: Bits.Guard<l>) -> Model.Positive(base,x,F.sqrt.finish(e,v,F.W2{h,l})):
  Native.Layout{_,factor,_,_,_,_,_,_,_,_,_} = layout
  Native.Exponent{raw,next,above,+ceiling} = exp
  Bits.Guard{g,_,rank} = guard
  +q = W.rank(base,F.W2{h,l})
  +r = W.rank(base,v)
  +m = Round.retained(base,h,l)
  +hi = Nat.mul(limb,base)
  +split = Round.split(base,h,l,g,factor,rank)
  +lower = Range.lower_at(Nat.is_lt(m,lo),g,n,q,r,m,lo,{==},split,low,ledger,fit)
  +upper = Range.upper_at(Nat.is_lt(m,hi),g,n,q,r,m,hi,{==},split,high,ledger)
  from_finished(base,F.sqrt.finish(e,v,F.W2{h,l}),b,x,n,m,q,r,lo,hi,pos,even,ceiling,chart,lower,low,high,ledger,fit,
    Native.exact(base,half,limb,lo,e,b,v,h,l,layout,Native.Exponent{raw,next,above,ceiling},lower,upper))

def exact(+base: Nat,+half: Nat,+limb: Nat,+e: U32,+lo: Nat,+x: Nat,+n: Nat,+v: F.W2,w: F.W2,
    pos: N.lt(0n,lo),even: {Mid.even(lo) == True{} : Bool},chart: {Nat.mul(n,L.pow2(Nat.double(Pack.exponent(e)))) == x : Nat},
    low: N.le(Root.square(Nat.double(lo)),n),high: N.lt(n,Root.square(Nat.double(Nat.mul(limb,base)))),
    ledger: {Nat.add(Root.square(W.rank(base,w)),W.rank(base,v)) == n : Nat},fit: N.lt(W.rank(base,v),Root.trial(W.rank(base,w))),
    +layout: Native.Layout<base,half,limb,lo>,normal: Pack.Normal<base,e>) -> Model.Positive(base,x,F.sqrt.finish(e,v,w)):
  match w:
    case F.W2{+h,+l}:
      Native.Layout{word,_,_,_,_,_,_,_,_,_,_} = layout
      Pack.Normal{encoding,headroom,lp,hp} = normal
      +b = Pack.exponent(e)
      from_range(base,half,limb,e,lo,b,x,n,v,h,l,pos,even,chart,low,high,ledger,fit,
        layout,Native.exponent(base,e,b,word,headroom,encoding,lp,hp),Bits.guard(l))
