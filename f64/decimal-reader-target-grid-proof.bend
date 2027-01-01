import Base
import ./f64.bend as F
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-target-radix-proof.bend as BaseGrid
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-target-bits-proof.bend as PackedBits
import ./decimal-reader-target-regular-proof.bend as R
import ./decimal-reader-plan-target-proof.bend as Planner
import ./decimal-reader-target-asymmetric-proof.bend as A
import ./decimal-reader-asymmetric-side-proof.bend as Side
import ./decimal-reader-right-midpoint-proof.bend as Cell
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-asymmetric-grid-proof.bend as Asym
import ./decimal-reader-target-seed-proof.bend as Seed
import ./decimal-reader-seed-proof.bend as SeedModel
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-target-kind-proof.bend as Kind
import ./decimal-printer-packed-proof.bend as Packed
import ./decimal-printer-fields-proof.bend as Fields
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-render-midpoint-proof.bend as Mid
import ./round-unit-add-proof.bend as U
import ./round-increment-proof.bend as Inc
import ./round-significand-proof.bend as Sig
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def finite(+h: U32,valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool}) -> N.lt(U32.to_nat(U.exp_word(h)),2047n):
  N.lt_of_le_of_lt(U32.to_nat(U.exp_word(h)),2046n,2047n,Fields.exp_room(h,valid),{==})

def exact_fields(+h: U32,+tiny: Bool,p: {U32.is_lt(Fields.exponent(h),1) == tiny : Bool},
    valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool}) -> Fields.FieldProof<h,tiny>:
  %p : Fields.FieldProof<h,_>
  Fields.exact(h,valid)

def below_at(+e: U32,+y: U32,+test: Bool,eq: {e == y : U32},p: {U32.is_lt(y,1) == test : Bool}) -> {U32.is_lt(e,1) == test : Bool}:
  %Equal.sym(U32,e,y,eq) : {U32.is_lt(_,1) == test : Bool}
  p

def not_below(+e: U32,p: N.le(1n,U32.to_nat(e))) -> {U32.is_lt(e,1) == False{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(e,1),Nat.is_lt(U32.to_nat(e),U32.to_nat(1)),L.u32_is_lt_nat(e,1)) : {_ == False{} : Bool}
  N.not_lt_of_le(1n,U32.to_nat(e),p)

def fit(+be: U32,+w: U32,e: {be == w : U32},p: N.le(U32.to_nat(w),2046n)) -> N.le(U32.to_nat(be),2046n):
  %Equal.sym(U32,be,w,e) : N.le(U32.to_nat(_),2046n)
  p

def rank_be(+be: U32,+w: U32,e: {be == w : U32}) -> {U32.to_nat(be) == U32.to_nat(w) : Nat}:
  Equal.cong(U32,Nat,U32.to_nat,be,w,e)

def adjusted(+radix: Nat,+h: U32,+l: U32,+t: U32,+C: Nat,+D: Nat,
    e: {Packed.adjust(h,l) == t : U32},p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),t),C,D):
  %e : Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),_),C,D)
  p

def adjust_at(+h: U32,+l: U32,+b: Bool,e: {Fields.near(h,l) == b : Bool}) -> {Packed.adjust(h,l) == F.u01(b) : U32}:
  Equal.cong(Bool,U32,F.u01,Fields.near(h,l),b,e)

def nz_tiny(+h: U32,+l: U32,e: {U.exp_word(h) == 0 : U32},p: {Packed.zero(h,l) == False{} : Bool}) ->
    {Kind.frac_zero(h,l) == False{} : Bool}:
  %e : {Bool.and(U32.is_zero(_),Kind.frac_zero(h,l)) == False{} : Bool}
  p

def regular_cell(+radix: Nat,+base: Nat,+half: Nat,+h: U32,+l: U32,+head: U32,+C: Nat,+D: Nat,
    word: {L.pow2(32n) == base : Nat},twice: {Nat.double(half) == base : Nat},bound: N.le(U32.to_nat(Fields.biased(h)),2046n),
    eq: {Fields.high(h) == head : U32},rank: {Big.value(radix,Packed.coeff(h,l)) == Inc.decode(base,F.W2{Fields.high(h),l}) : Nat},
    sym: {Fields.near(h,l) == False{} : Bool},p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Cell.NormalCell(Grid.even(base,F.W2{head,l}),Inc.decode(base,F.W2{head,l}),C,D,Offset.plus(Fields.biased(h),1075),Offset.minus(Fields.biased(h),1075)):
  R.cell(radix,base,half,h,l,head,C,D,Fields.biased(h),word,twice,bound,Seed.seed_rank(radix,base,h,l,head,rank,eq),adjusted(radix,h,l,0,C,D,adjust_at(h,l,False{},sym),p))

def subnormal_at(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    +word: {L.pow2(32n) == base : Nat},rw: {L.pow2(16n) == radix : Nat},square: {Nat.mul(radix,radix) == base : Nat},rp: N.lt(0n,radix),
    bp: N.lt(0n,base),twice: {Nat.double(half) == base : Nat},limit: {L.pow2(21n) == lim : Nat},zero: {U.exp_word(h) == 0 : U32},
    sym: {Fields.near(h,l) == False{} : Bool},dp: N.lt(0n,D),
    center: {Nat.add(Offset.plus(Fields.biased(h),1075),1075n) == Nat.add(1n,Offset.minus(Fields.biased(h),1075)) : Nat},
    hi: N.lt(Inc.decode(base,F.W2{Sig.fraction(h),l}),L.pow2(53n)),
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D),
    f: Fields.FieldProof<h,True{}>,nz: {Kind.frac_zero(h,l) == False{} : Bool},bound: N.le(U32.to_nat(Fields.biased(h)),2046n)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  Fields.FieldProof{unused,max,sig} = f
  +head = Sig.fraction(h)
  +be = Fields.biased(h)
  Planner.subnormal(base,lim,C,D,Offset.plus(be,1075),Offset.minus(be,1075),h,l,word,limit,zero,dp,center,hi,
    Packed.sum_positive(U32.is_zero(head),U32.is_zero(l),head,l,base,{==},{==},nz,bp),
    regular_cell(radix,base,half,h,l,head,C,D,word,twice,bound,sig,PackedBits.value(base,radix,h,l,rw,word,square,rp),sym,p))

def subnormal(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,+zero: {U.exp_word(h) == 0 : U32},+bias: {Fields.biased(h) == 1 : U32},
    valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},nonzero: {Packed.zero(h,l) == False{} : Bool},
    dp: N.lt(0n,D),sym: {Fields.near(h,l) == False{} : Bool},p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  BaseGrid.Radix{+word,half_word,square,rp,bp,twice,+limit,lim_rank,space,carry} = cfg
  +be = Fields.biased(h)
  +s = Sig.fraction(h)
  +center = Seed.center(be,1n,rank_be(be,1,bias),Offset.exact(be,1075))
  +hi0 = R.room(base,s,l,lim,Nat.double(L.pow2(52n)),word,
    (%limit : N.lt(U32.to_nat(s),_); N.lt_trans(U32.to_nat(s),L.pow2(20n),L.pow2(21n),Sig.fraction_room(h),Field.pow2_lt(20n,21n,{==}))),carry)
  +hi = Packed.lt_top(Inc.decode(base,F.W2{s,l}),Nat.double(L.pow2(52n)),L.pow2(53n),Packed.power_double(52n),hi0)
  subnormal_at(radix,base,half,lim,h,l,C,D,word,half_word,square,rp,bp,twice,limit,zero,sym,dp,center,hi,p,
    exact_fields(h,True{},below_at(U.exp_word(h),0,True{},zero,{==}),valid),nz_tiny(h,l,zero,nonzero),fit(be,1,bias,{==}))

type Ordinary<-h: U32,-l: U32> is Data:
  First{one: {U.exp_word(h) == 1 : U32}}
  Rest{above: N.lt(1n,U32.to_nat(U.exp_word(h))),nz: {Kind.frac_zero(h,l) == False{} : Bool}}

def emit_regular(+base: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,+a: Nat,+q: Nat,route: Ordinary<h,l>,
    +word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},+bp: N.lt(0n,base),dp: N.lt(0n,D),
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    hi: N.lt(Inc.decode(base,F.W2{U.sig_word(h),l}),L.pow2(53n)),fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),
    inside: Cell.NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  match route:
    case First{one}:
      +eq = rank_be(U.exp_word(h),1,one)
      Planner.min_normal(base,lim,C,D,a,q,h,l,word,limit,eq,dp,
        (%eq : {Nat.add(a,1075n) == Nat.add(_,q) : Nat}; center),hi,Packed.normal_positive(h,l,base,bp,Sig.sig_range(h)),inside)
    case Rest{above,nz}:
      Planner.regular(base,lim,C,D,a,q,h,l,word,limit,dp,center,above,fin,PackedBits.normal_above(base,h,l,bp,word,nz),
        hi,Packed.normal_positive(h,l,base,bp,Sig.sig_range(h)),inside)

def normal_room(+base: Nat,+l: U32,+lim: Nat,+top: Nat,+pick: U32,+head: U32,
    word: {L.pow2(32n) == base : Nat},limit: {L.pow2(21n) == lim : Nat},eq: {pick == head : U32},
    room: N.lt(U32.to_nat(pick),L.pow2(21n)),carry: {Nat.mul(lim,base) == top : Nat}) -> N.lt(Inc.decode(base,F.W2{head,l}),top):
  R.room(base,head,l,lim,top,word,(%limit : N.lt(U32.to_nat(head),_); %eq : N.lt(U32.to_nat(_),L.pow2(21n)); room),carry)

def regular_at(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    route: Ordinary<h,l>,cfg: BaseGrid.Radix<radix,base,half,lim>,+bias: {Fields.biased(h) == U.exp_word(h) : U32},
    dp: N.lt(0n,D),fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),f: Fields.FieldProof<h,False{}>,sym: {Fields.near(h,l) == False{} : Bool},
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  BaseGrid.Radix{+word,rw,square,rp,bp,twice,+limit,lim_rank,space,carry} = cfg
  Fields.FieldProof{room,bound,+sig} = f
  +be = Fields.biased(h)
  +head = U.sig_word(h)
  +hi0 = normal_room(base,l,lim,Nat.double(L.pow2(52n)),Fields.high(h),head,word,limit,sig,room,carry)
  +hi = Packed.lt_top(Inc.decode(base,F.W2{head,l}),Nat.double(L.pow2(52n)),L.pow2(53n),Packed.power_double(52n),hi0)
  emit_regular(base,lim,h,l,C,D,Offset.plus(be,1075),Offset.minus(be,1075),route,word,limit,bp,dp,
    Seed.center(be,U32.to_nat(U.exp_word(h)),rank_be(be,U.exp_word(h),bias),Offset.exact(be,1075)),hi,fin,
    regular_cell(radix,base,half,h,l,head,C,D,word,twice,bound,sig,PackedBits.value(base,radix,h,l,rw,word,square,rp),sym,p))

def bottom_bias(+h: U32,+zero: {Fields.biased(h) == 1 : U32},one: {U.exp_word(h) == 1 : U32}) -> {Fields.biased(h) == U.exp_word(h) : U32}:
  Equal.trans(U32,Fields.biased(h),1,U.exp_word(h),zero,Equal.sym(U32,U.exp_word(h),1,one))

def boundary_at(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,+frac: {Sig.fraction(h) == 0 : U32},+above: N.lt(1n,U32.to_nat(U.exp_word(h))),+fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    which: Side.Chosen<C,D,a,Nat.add(q,1n),52n>,p: Asym.Asymmetric(L.pow2(52n),C,D,a,Nat.add(q,1n))) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  match cfg which:
    case BaseGrid.Radix{+word,rw,square,rp,bp,twice,limit,+lim_rank,space,carry} Side.Previous{side,band}:
      +m = L.pow2(52n)
      A.fine(base,half,lim,C,D,a,q,h,m,2097152,word,twice,space,lim_rank,frac,fin,A.earlier(U32.to_nat(U.exp_word(h)),above),center,
        A.rank_zero(base,2097152,lim,Nat.double(m),lim_rank,carry),
        Packed.lt_top(0n,L.pow2(53n),Nat.double(m),Equal.sym(Nat,Nat.double(m),L.pow2(53n),Packed.power_double(52n)),Field.pow2_pos(53n)),band,side,p)
    case BaseGrid.Radix{+word,rw,square,rp,bp,twice,limit,lim_rank,space,carry} Side.Current{side,band}:
      +m = L.pow2(52n)
      A.coarse(base,half,lim,C,D,a,q,h,m,word,twice,limit,fin,N.le_of_lt(1n,U32.to_nat(U.exp_word(h)),above),center,
        A.hidden(base,h,m,Target.hidden_only(h,frac),Packed.hidden_power(base,word)),Field.pow2_pos(52n),band,side,p)

def boundary_cell(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,frac: {Sig.fraction(h) == 0 : U32},above: N.lt(1n,U32.to_nat(U.exp_word(h))),fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},dp: N.lt(0n,D),
    p: Asym.Asymmetric(L.pow2(52n),C,D,a,Nat.add(q,1n))) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  (+lo,+hi) = p
  boundary_at(radix,base,half,lim,h,C,D,a,q,cfg,frac,above,fin,center,Side.exact(C,D,a,Nat.add(q,1n),52n,dp,(lo,hi)),(lo,hi))

def asymmetric_model(+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+v: Nat,+even: Bool,
    bit: {even == True{} : Bool},shift: {v == 1n : Nat},
    p: Mid.rational_at(even,SeedModel.model(m,a,Nat.add(q,v),v),C,D)) -> Asym.Asymmetric(m,C,D,a,Nat.add(q,1n)):
  Seed.asym(m,C,D,a,q,
    (%bit : Mid.rational_at(_,SeedModel.model(m,a,Nat.add(q,1n),1n),C,D);
     %shift : Mid.rational_at(even,(j => SeedModel.model(m,a,Nat.add(q,j),j))(_),C,D);
     p))

def boundary_seed(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+C: Nat,+D: Nat,
    +cfg: BaseGrid.Radix<radix,base,half,lim>,+frac: {Sig.fraction(h) == 0 : U32},+above: N.lt(1n,U32.to_nat(U.exp_word(h))),+bias: {Fields.biased(h) == U.exp_word(h) : U32},
    +fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),+bound: N.le(U32.to_nat(Fields.biased(h)),2046n),dp: N.lt(0n,D),asym: {Fields.near(h,0) == True{} : Bool},
    high: {Fields.high(h) == 1048576 : U32},p: Mid.rational_at(Packed.parity(0),Seed.actual(radix,h,0,Fields.biased(h),Packed.adjust(h,0)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  BaseGrid.Radix{+word,rw,square,rp,bp,twice,limit,lim_rank,space,carry} = cfg
  +be = Fields.biased(h)
  +m = L.pow2(52n)
  +rank0 = Seed.seed_rank(radix,base,h,0,1048576,PackedBits.value(base,radix,h,0,rw,word,square,rp),high)
  +rank1 = A.rank_zero(base,1048576,U32.to_nat(1048576),m,{==},Packed.hidden_power(base,word))
  +rank = Equal.trans(Nat,Big.value(radix,Packed.coeff(h,0)),Inc.decode(base,F.W2{1048576,0}),m,rank0,rank1)
  boundary_cell(radix,base,half,lim,h,C,D,Offset.plus(be,1075),Offset.minus(be,1075),cfg,frac,above,fin,
    Seed.center(be,U32.to_nat(U.exp_word(h)),rank_be(be,U.exp_word(h),bias),Offset.exact(be,1075)),dp,
    asymmetric_model(m,C,D,Offset.plus(be,1075),Offset.minus(be,1075),U32.to_nat(1),Packed.parity(0),{==},{==},
      Seed.shifted(radix,base,h,0,be,1,m,C,D,word,bound,{==},rank,adjusted(radix,h,0,1,C,D,adjust_at(h,0,True{},asym),p))))

def from_high(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,frac: {Sig.fraction(h) == 0 : U32},above: N.lt(1n,U32.to_nat(U.exp_word(h))),+bias: {Fields.biased(h) == U.exp_word(h) : U32},
    +fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),dp: N.lt(0n,D),near: {Fields.near(h,0) == True{} : Bool},+low: {l == 0 : U32},
    words: {Fields.high(h) == 1048576 : U32} & {0 == 0 : U32},
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  (high,unused) = words
  %Equal.sym(U32,l,0,low) : Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,_}>
  boundary_seed(radix,base,half,lim,h,C,D,cfg,frac,above,bias,fin,
    fit(Fields.biased(h),U.exp_word(h),bias,N.le_of_lt_succ(U32.to_nat(U.exp_word(h)),2046n,fin)),dp,near,high,
    (%low : Mid.rational_at(Packed.parity(_),Seed.actual(radix,h,_,Fields.biased(h),Packed.adjust(h,_)),C,D); p))

def boundary(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,frac: {Sig.fraction(h) == 0 : U32},above: N.lt(1n,U32.to_nat(U.exp_word(h))),bias: {Fields.biased(h) == U.exp_word(h) : U32},
    +fin: N.lt(U32.to_nat(U.exp_word(h)),2047n),dp: N.lt(0n,D),asym: {Fields.near(h,l) == True{} : Bool},+low: {l == 0 : U32},
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  +eq = Equal.cong(U32,Bool,j => Fields.near(h,j),l,0,low)
  +near = Equal.trans(Bool,Fields.near(h,0),Fields.near(h,l),True{},Equal.sym(Bool,Fields.near(h,l),Fields.near(h,0),eq),asym)
  from_high(radix,base,half,lim,h,l,C,D,cfg,frac,above,bias,fin,dp,near,low,Fields.near_exact(h,0,near),p)

def at(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    kind: Kind.TargetKind<h,l>,cfg: BaseGrid.Radix<radix,base,half,lim>,
    +valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},nonzero: {Packed.zero(h,l) == False{} : Bool},dp: N.lt(0n,D),
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  match kind:
    case Kind.Tiny{zero,bias,sym}: subnormal(radix,base,half,lim,h,l,C,D,cfg,zero,bias,valid,nonzero,dp,sym,p)
    case Kind.Bottom{+one,bias,sym}:
      regular_at(radix,base,half,lim,h,l,C,D,First{one},cfg,bottom_bias(h,bias,one),dp,finite(h,valid),
        exact_fields(h,False{},below_at(U.exp_word(h),1,False{},one,{==}),valid),sym,p)
    case Kind.Interior{+above,bias,nz,sym}:
      regular_at(radix,base,half,lim,h,l,C,D,Rest{above,nz},cfg,bias,dp,finite(h,valid),
        exact_fields(h,False{},not_below(U.exp_word(h),N.le_of_lt(1n,U32.to_nat(U.exp_word(h)),above)),valid),sym,p)
    case Kind.Boundary{above,bias,frac,low,asym}:
      boundary(radix,base,half,lim,h,l,C,D,cfg,frac,above,bias,finite(h,valid),dp,asym,low,p)

def exact(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+h: U32,+l: U32,+C: Nat,+D: Nat,
    cfg: BaseGrid.Radix<radix,base,half,lim>,valid: {U32.is_eq(Fields.exponent(h),2047) == False{} : Bool},
    nonzero: {Packed.zero(h,l) == False{} : Bool},dp: N.lt(0n,D),
    p: Mid.rational_at(Packed.parity(l),Seed.actual(radix,h,l,Fields.biased(h),Packed.adjust(h,l)),C,D)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,l}>:
  at(radix,base,half,lim,h,l,C,D,Kind.exact(h,l),cfg,valid,nonzero,dp,p)
