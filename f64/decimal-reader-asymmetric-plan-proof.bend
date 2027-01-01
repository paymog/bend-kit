import Base
import ./f64.bend as F
import ./decimal-reader-asymmetric-grid-proof.bend as Asym
import ./decimal-reader-plan-proof.bend as Plan
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-align-proof.bend as Add
import ./round-unit-add-proof.bend as U
import ./round-increment-proof.bend as Inc
import ./round-significand-proof.bend as Sig
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cell(+base: Nat,+w: F.W2,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,
    even: {Grid.even(base,w) == True{} : Bool},rank: {Inc.decode(base,w) == m : Nat},source: Mid.NormalCell(True{},m,C,D,a,q)) ->
    Mid.NormalCell(Grid.even(base,w),Inc.decode(base,w),C,D,a,q):
  %Equal.sym(Bool,Grid.even(base,w),True{},even) : Mid.NormalCell(_,Inc.decode(base,w),C,D,a,q)
  %Equal.sym(Nat,Inc.decode(base,w),m,rank) : Mid.NormalCell(True{},_,C,D,a,q)
  source

def next_exp(+base: Nat,+e: U32,+be: Nat,+exp: U32,word: {L.pow2(32n) == base : Nat},+room: N.lt(6142n,base),
    finite: N.le(U32.to_nat(exp),2046n),+adj: {Nat.add(be,1n) == U32.to_nat(exp) : Nat},rank: {U32.to_nat(e) == Nat.add(4096n,be) : Nat}) ->
    {U32.to_nat(U32.add(e,1)) == Nat.add(4096n,U32.to_nat(exp)) : Nat}:
  +b = Nat.add(4096n,be)
  +z = Nat.add(4096n,U32.to_nat(exp))
  +sum = Nat.add(b,1n)
  +exact = Equal.trans(Nat,sum,Nat.add(4096n,Nat.add(be,1n)),z,N.add_assoc(4096n,be,1n),
    Equal.cong(Nat,Nat,j => Nat.add(4096n,j),Nat.add(be,1n),U32.to_nat(exp),adj))
  +fit : N.lt(sum,base) = (%Equal.sym(Nat,sum,z,exact) : N.lt(_,base);
    N.lt_of_le_of_lt(z,6142n,base,N.add_le_add_left(U32.to_nat(exp),2046n,4096n,finite),room))
  Equal.trans(Nat,U32.to_nat(U32.add(e,1)),sum,z,Add.add_width(e,1,b,1n,base,word,rank,{==},fit),exact)

def fine(+base: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+be: Nat,+m: Nat,+h: U32,+carry: U32,
    +word: {L.pow2(32n) == base : Nat},+room: N.lt(6142n,base),+limit: {U32.to_nat(carry) == lim : Nat},
    +frac: {Sig.fraction(h) == 0 : U32},+finite: N.lt(U32.to_nat(U.exp_word(h)),2047n),+adj: {Nat.add(be,1n) == U32.to_nat(U.exp_word(h)) : Nat},
    above: N.le(1n,be),bounded: N.le(be,2046n),center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    even: {Grid.even(base,F.W2{carry,0}) == True{} : Bool},rank: {Inc.decode(base,F.W2{carry,0}) == Nat.double(m) : Nat},
    positive: N.le(1n,Inc.decode(base,F.W2{carry,0})),
    physical: Band.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(52n,a)>,side: N.lt(Asym.Point(C,q),Asym.Center(m,D,a)),inside: Asym.Asymmetric(m,C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  +w : F.W2 = F.W2{carry,0}
  Out.Built{Plan.GridPlan{w,a,q,be,center,cell(base,w,Nat.double(m),C,D,a,q,even,rank,Asym.fine(m,C,D,a,q,side,inside)),Plan.Normal{physical,above},bounded,
    e => index => Target.carry(base,lim,e,h,carry,limit,frac,finite,
      next_exp(base,e,be,U.exp_word(h),word,room,N.le_of_lt_succ(U32.to_nat(U.exp_word(h)),2046n,finite),adj,index))},positive}

def coarse(+base: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+m: Nat,+h: U32,
    +word: {L.pow2(32n) == base : Nat},+limit: {L.pow2(21n) == lim : Nat},+finite: N.lt(U32.to_nat(U.exp_word(h)),2047n),
    above: N.le(1n,U32.to_nat(U.exp_word(h))),center: {Nat.add(1n+a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    even: {Grid.even(base,F.W2{U.sig_word(h),0}) == True{} : Bool},rank: {Inc.decode(base,F.W2{U.sig_word(h),0}) == m : Nat},
    positive: N.le(1n,Inc.decode(base,F.W2{U.sig_word(h),0})),
    physical: Band.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(52n,1n+a)>,side: N.le(Asym.Center(m,D,a),Asym.Point(C,q)),inside: Asym.Asymmetric(m,C,D,a,q)) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  +w : F.W2 = F.W2{U.sig_word(h),0}
  +be = U32.to_nat(U.exp_word(h))
  Out.Built{Plan.GridPlan{w,1n+a,q,be,center,cell(base,w,m,C,D,1n+a,q,even,rank,Asym.coarse(m,C,D,a,q,side,inside)),Plan.Normal{physical,above},
    N.le_of_lt_succ(be,2046n,finite),e => index => Target.normal(base,lim,e,h,0,word,limit,finite,index)},positive}
