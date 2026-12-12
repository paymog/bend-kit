import Base
import ./f64.bend as F
import ./sqrt-finish-bits-proof.bend as Guard
import ./sqrt-finish-round-proof.bend as Round
import ./sqrt-finish-fields-proof.bend as Fields
import ./sqrt-midpoint-proof.bend as Mid
import ./decimal-nearest-proof.bend as Near
import ./round-increment-proof.bend as Inc
import ./round-forward-pack-route-proof.bend as Route
import ./round-forward-pack-flags-proof.bend as Flags
import ./round-forward-pack-bits-proof.bend as Bits
import ./decimal-cache-product-interval-proof.bend as Cast
import ./decimal-fast-floor-proof.bend as Strict
import ./sqrt-loop-bound-proof.bend as Loop
import ./decimal-reader-grid-proof.bend as Grid
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Exponent<-e: U32,-be: Nat> is Data:
  Exponent{raw: {U32.to_nat(U32.sub(e,4096)) == be : Nat},next: {U32.to_nat(U32.sub(U32.add(e,1),4096)) == 1n+be : Nat},
    above: N.lt(1n,be),finite: N.lt(1n+be,U32.to_nat(2047))}

def subtract_bias(+e: U32,+v: Nat,+be: Nat,+rank: {U32.to_nat(e) == v : Nat},+ledger: {Nat.add(U32.to_nat(4096),be) == v : Nat}) ->
    {U32.to_nat(U32.sub(e,4096)) == be : Nat}:
  +bias = U32.to_nat(4096)
  +n = U32.to_nat(U32.sub(e,4096))
  +lo = Cast.le_right_at(bias,Nat.add(bias,be),v,ledger,N.le_add_right(bias,be))
  +room = Cast.le_right_at(bias,v,U32.to_nat(e),Equal.sym(Nat,U32.to_nat(e),v,rank),lo)
  N.add_left_cancel(bias,n,be,Equal.trans(Nat,Nat.add(bias,n),v,Nat.add(bias,be),L.u32_sub_prefix(e,4096,v,room,rank),
    Equal.sym(Nat,Nat.add(bias,be),v,ledger)))

def exponent(+base: Nat,+e: U32,+be: Nat,word: {L.pow2(32n) == base : Nat},room: N.lt(1n+U32.to_nat(e),base),
    +ledger: {Nat.add(U32.to_nat(4096),be) == U32.to_nat(e) : Nat},above: N.lt(1n,be),fit: N.lt(1n+be,U32.to_nat(2047))) -> Exponent<e,be>:
  +bias = U32.to_nat(4096)
  +r = U32.to_nat(e)
  +new = Equal.trans(Nat,Nat.add(bias,1n+be),1n+Nat.add(bias,be),1n+r,N.add_succ(bias,be),
    Equal.cong(Nat,Nat,k => 1n+k,Nat.add(bias,be),r,ledger))
  Exponent{subtract_bias(e,r,be,{==},ledger),subtract_bias(U32.add(e,1),1n+r,1n+be,Route.bump_rank(base,e,word,room),new),above,fit}

type Layout<-base: Nat,-half: Nat,-limb: Nat,-lo: Nat> is Data:
  Layout{word: {L.pow2(32n) == base : Nat},factor: {Nat.mul(L.pow2(31n),L.pow2(1n)) == base : Nat},radix: {Nat.double(half) == base : Nat},
    cut: {U32.to_nat(2097152) == limb : Nat},limb_power: {limb == Nat.double(L.pow2(20n)) : Nat},hidden_word: {U32.to_nat(1048576) == L.pow2(20n) : Nat},
    hidden: {Nat.mul(L.pow2(20n),base) == lo : Nat},carry: {Nat.mul(limb,base) == Nat.double(lo) : Nat},
    limb_room: N.lt(limb,base),pos: N.lt(0n,base),exp_room: N.le(U32.to_nat(2047),L.pow2(11n))}

def limb_lt(+a: U32,+cut: U32,+lim: Nat,+b: Bool,rank: {U32.to_nat(cut) == lim : Nat},test: {U32.is_lt(a,cut) == b : Bool}) ->
    {Nat.is_lt(U32.to_nat(a),lim) == b : Bool}:
  +p = U32.to_nat(a)
  +q = U32.to_nat(cut)
  +x = Nat.is_lt(p,q)
  +y = Nat.is_lt(p,lim)
  Equal.trans(Bool,y,x,b,Equal.cong(Nat,Bool,t => Nat.is_lt(p,t),lim,q,Equal.sym(Nat,q,lim,rank)),
    Equal.trans(Bool,x,U32.is_lt(a,cut),b,Equal.sym(Bool,U32.is_lt(a,cut),x,L.u32_is_lt_nat(a,cut)),test))

def normal(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+e: U32,+be: Nat,+a: U32,+b: U32,+m: Nat,
    layout: Layout<base,half,limb,lo>,+ex: {U32.to_nat(U32.sub(e,4096)) == be : Nat},+above: N.lt(1n,be),fit: N.lt(be,U32.to_nat(2047)),
    low: N.le(lo,m),high: N.lt(m,Nat.mul(limb,base)),+rank: {Inc.decode(base,F.W2{a,b}) == m : Nat}) ->
    Fields.Normal<base,F.round.pack(0,e,a,b),be,m,lo>:
  Layout{+word,_,radix,+cut,limb_power,+hidden_word,+hidden,_,_,pos,exp_room} = layout
  +cut0 = L.pow2(20n)
  +u = U32.sub(e,4096)
  +ep = U32.to_nat(u)
  +a0 = U32.to_nat(a)
  +out_fit = Loop.lt_left(ep,be,U32.to_nat(2047),ex,fit)
  +p : N.lt(0n,ep) = (%Equal.sym(Nat,ep,be,ex) : N.lt(0n,_); N.lt_trans(0n,1n,be,{==},above))
  +wide = Flags.less_flag(base,a,b,1048576,m,cut0,lo,False{},word,hidden_word,hidden,rank,N.not_lt_of_le(lo,m,low))
  +below = Flags.less_flag(base,a,b,2097152,m,limb,Nat.mul(limb,base),True{},word,cut,{==},rank,high)
  +alo = N.le_of_not_lt(a0,cut0,limb_lt(a,1048576,cut0,False{},hidden_word,wide))
  +ahi = Strict.lt_right_at(a0,limb,Nat.double(cut0),limb_power,limb_lt(a,2097152,limb,True{},cut,below))
  +bits = Bits.exact(False{},u,a,b,N.lt_of_lt_of_le(ep,U32.to_nat(2047),L.pow2(11n),out_fit,exp_room))
  Fields.emitted(base,half,e,a,b,be,m,lo,radix,pos,ex,above,out_fit,p,alo,ahi,wide,rank,hidden,bits)

def normal_for(+base: Nat,+be: Nat,+m: Nat,+lo: Nat,+src: F.F64,+dst: F.F64,
    eq: {src == dst : F.F64},fields: Fields.Normal<base,dst,be,m,lo>) -> Fields.Normal<base,src,be,m,lo>:
  %Equal.sym(F.F64,src,dst,eq) : Fields.Normal<base,_,be,m,lo>
  fields

type PackedRoot<-base: Nat,-out: F.F64,-be: Nat,-lo: Nat,-hi: Nat,-k: Nat> is Data:
  KeptRoot{in_binade: N.lt(k,hi),fields: Fields.Normal<base,out,be,k,lo>}
  CarriedRoot{end: {k == hi : Nat},size: {hi == Nat.double(lo) : Nat},fields: Fields.Normal<base,out,1n+be,lo,lo>}

def decode_zero(+base: Nat,+a: U32) -> {Inc.decode(base,F.W2{a,0}) == Nat.mul(U32.to_nat(a),base) : Nat}:
  +d = Inc.decode(base,F.W2{a,0})
  +p = Nat.mul(U32.to_nat(a),base)
  +z = Nat.add(p,U32.to_nat(0))
  Equal.trans(Nat,d,z,p,{==},
    Equal.trans(Nat,z,Nat.add(p,0n),p,Equal.cong(Nat,Nat,k => Nat.add(p,k),U32.to_nat(0),0n,{==}),N.add_zero(p)))

def hidden_rank(+base: Nat,+lo: Nat,word: {U32.to_nat(1048576) == L.pow2(20n) : Nat},hidden: {Nat.mul(L.pow2(20n),base) == lo : Nat}) ->
    {Inc.decode(base,F.W2{1048576,0}) == lo : Nat}:
  +p = Nat.mul(U32.to_nat(1048576),base)
  +q = Nat.mul(L.pow2(20n),base)
  +d = Inc.decode(base,F.W2{1048576,0})
  Equal.trans(Nat,d,p,lo,decode_zero(base,1048576),
    Equal.trans(Nat,p,q,lo,Equal.cong(Nat,Nat,t => Nat.mul(t,base),U32.to_nat(1048576),L.pow2(20n),word),hidden))

def double_grows(+v: Nat,live: N.lt(0n,v)) -> N.lt(v,Nat.double(v)):
  +n = Nat.add(v,0n)
  +p = Nat.add(v,v)
  %Equal.sym(Nat,v,n,N.add_zero_sym(v)) : N.lt(_,Nat.double(v))
  %Equal.sym(Nat,Nat.double(v),p,N.double_eq_add(v)) : N.lt(n,_)
  N.add_lt_add_left(0n,v,v,live)

def carry_case(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+e: U32,+be: Nat,+a: U32,+b: U32,+k: Nat,+src: F.F64,
    +layout: Layout<base,half,limb,lo>,next: {U32.to_nat(U32.sub(U32.add(e,1),4096)) == 1n+be : Nat},above: N.lt(1n,be),fit: N.lt(1n+be,U32.to_nat(2047)),
    rank: {Inc.decode(base,F.W2{a,b}) == k : Nat},high: N.le(Inc.decode(base,F.W2{a,b}),Nat.mul(limb,base)),
    test: {Nat.is_lt(Inc.decode(base,F.W2{a,b}),Nat.mul(limb,base)) == False{} : Bool},
    step: {src == F.round.pack(0,U32.add(e,1),1048576,0) : F.F64}) -> PackedRoot<base,src,be,lo,Nat.mul(limb,base),k>:
  Layout{_,_,_,_,_,hidden_word,hidden,+size,_,pos,_} = layout
  +q = Inc.decode(base,F.W2{a,b})
  +hi = Nat.mul(limb,base)
  +end = Equal.trans(Nat,k,q,hi,Equal.sym(Nat,q,k,rank),Flags.cut_rank(q,hi,high,test))
  +nz = Strict.lt_right_at(0n,Nat.mul(L.pow2(20n),base),lo,hidden,Grid.mul_pos(L.pow2(20n),base,Field.pow2_pos(20n),pos))
  +grow = Strict.lt_right_at(lo,Nat.double(lo),hi,Equal.sym(Nat,hi,Nat.double(lo),size),double_grows(lo,nz))
  +out = F.round.pack(0,U32.add(e,1),1048576,0)
  +next_up = N.lt_of_lt_of_le(1n,be,1n+be,above,N.le_succ(be))
  CarriedRoot{end,size,normal_for(base,1n+be,lo,lo,src,out,step,
    normal(base,half,limb,lo,U32.add(e,1),1n+be,1048576,0,lo,layout,next,next_up,fit,N.le_refl(lo),grow,hidden_rank(base,lo,hidden_word,hidden)))}

def keep_case(keep: Bool,+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+e: U32,+be: Nat,w: F.W2,+k: Nat,+src: F.F64,
    +layout: Layout<base,half,limb,lo>,exp: Exponent<e,be>,+rank: {Inc.decode(base,w) == k : Nat},
    low: N.le(lo,Inc.decode(base,w)),high: N.le(Inc.decode(base,w),Nat.mul(limb,base)),
    test: {Nat.is_lt(Inc.decode(base,w),Nat.mul(limb,base)) == keep : Bool},step: {src == Near.carry_of(0,e,w,keep) : F.F64}) ->
    PackedRoot<base,src,be,lo,Nat.mul(limb,base),k>:
  match keep w exp:
    case True{} F.W2{+a,+b} Exponent{raw,_,above,fit}:
      +q = Inc.decode(base,F.W2{a,b})
      +hi = Nat.mul(limb,base)
      +in_binade = Loop.lt_left(k,q,hi,Equal.sym(Nat,q,k,rank),test)
      +old_fit = N.lt_of_le_of_lt(be,1n+be,U32.to_nat(2047),N.le_succ(be),fit)
      KeptRoot{in_binade,normal_for(base,be,k,lo,src,F.round.pack(0,e,a,b),step,
        normal(base,half,limb,lo,e,be,a,b,k,layout,raw,above,old_fit,Cast.le_right_at(lo,q,k,rank,low),in_binade,rank))}
    case False{} F.W2{+a,+b} Exponent{_,next,above,fit}:
      carry_case(base,half,limb,lo,e,be,a,b,k,src,layout,next,above,fit,rank,high,test,step)

type FinishedRoot<-base: Nat,-out: F.F64,-be: Nat,-lo: Nat,-hi: Nat,-m: Nat,-q: Nat,-r: Nat> is Data:
  FinishedRoot{+guard: Bool,split: {q == Mid.guarded(guard,m) : Nat},pack: PackedRoot<base,out,be,lo,hi,Mid.choose(guard,r,m)>}

def pack_selected(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+e: U32,+be: Nat,+rem: F.W2,+h: U32,+l: U32,
    layout: Layout<base,half,limb,lo>,exp: Exponent<e,be>,lo_fit: N.le(lo,Round.retained(base,h,l)),
    selected: Round.Selected<base,limb,e,rem,h,l>) ->
    FinishedRoot<base,F.sqrt.finish(e,rem,F.W2{h,l}),be,lo,Nat.mul(limb,base),Round.retained(base,h,l),Near.rank(base,F.W2{h,l}),Near.rank(base,rem)>:
  Round.Selected{+g,+w,split,rank,growth,high,emit} = selected
  +src = F.sqrt.finish(e,rem,F.W2{h,l})
  +raw = Inc.decode(base,w)
  +k = Mid.choose(g,Near.rank(base,rem),Round.retained(base,h,l))
  +low = N.le_trans(lo,Round.retained(base,h,l),raw,lo_fit,growth)
  FinishedRoot{g,split,keep_case(Nat.is_lt(raw,Nat.mul(limb,base)),base,half,limb,lo,e,be,w,k,src,layout,exp,rank,low,high,{==},emit)}

def exact(+base: Nat,+half: Nat,+limb: Nat,+lo: Nat,+e: U32,+be: Nat,+rem: F.W2,+h: U32,+l: U32,
    +layout: Layout<base,half,limb,lo>,exp: Exponent<e,be>,low: N.le(lo,Round.retained(base,h,l)),high: N.lt(Round.retained(base,h,l),Nat.mul(limb,base))) ->
    FinishedRoot<base,F.sqrt.finish(e,rem,F.W2{h,l}),be,lo,Nat.mul(limb,base),Round.retained(base,h,l),Near.rank(base,F.W2{h,l}),Near.rank(base,rem)>:
  Layout{word,factor,radix,cut,_,_,_,_,limb_room,pos,_} = layout
  pack_selected(base,half,limb,lo,e,be,rem,h,l,layout,exp,low,Round.from_guard(base,half,limb,e,rem,h,l,word,factor,radix,cut,limb_room,pos,high,Guard.guard(l)))
