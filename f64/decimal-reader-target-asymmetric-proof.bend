import Base
import ./f64.bend as F
import ./decimal-reader-asymmetric-grid-proof.bend as Asym
import ./decimal-reader-asymmetric-plan-proof.bend as Plan
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-ready-plan-proof.bend as Out
import ./decimal-reader-target-bits-proof.bend as PackedBits
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-negative-scale-proof.bend as Add
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-printer-packed-proof.bend as Packed
import ./round-unit-add-proof.bend as U
import ./round-increment-proof.bend as Inc
import ./round-significand-proof.bend as Sig
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def rank_zero(+base: Nat,+a: U32,+b: Nat,+m: Nat,low: {U32.to_nat(a) == b : Nat},product: {Nat.mul(b,base) == m : Nat}) ->
    {Inc.decode(base,F.W2{a,0}) == m : Nat}:
  +q = Nat.mul(U32.to_nat(a),base)
  Equal.trans(Nat,Inc.decode(base,F.W2{a,0}),q,m,N.add_zero(q),
    Equal.trans(Nat,q,Nat.mul(b,base),m,Equal.cong(Nat,Nat,n => Nat.mul(n,base),U32.to_nat(a),b,low),product))

def hidden(+base: Nat,+h: U32,+m: Nat,sig: {U.sig_word(h) == 1048576 : U32},product: {Nat.mul(U32.to_nat(1048576),base) == m : Nat}) ->
    {Inc.decode(base,F.W2{U.sig_word(h),0}) == m : Nat}:
  rank_zero(base,U.sig_word(h),U32.to_nat(1048576),m,Equal.cong(U32,Nat,U32.to_nat,U.sig_word(h),1048576,sig),product)

def rank_pos(+q: Nat,+n: Nat,eq: {q == n : Nat},p: N.lt(0n,n)) -> N.le(1n,q):
  %Equal.sym(Nat,q,n,eq) : N.le(1n,_)
  N.succ_le_of_lt(0n,n,p)

def coarse_center(+a: Nat,+q: Nat,+e: Nat,+b: Nat,eq: {Nat.add(a,b) == Nat.add(e,q) : Nat}) ->
    {Nat.add(1n+a,b) == Nat.add(e,Nat.add(q,1n)) : Nat}:
  +x = Nat.add(a,b)
  +y = Nat.add(e,q)
  +z = Nat.add(y,1n)
  +inc = Equal.trans(Nat,1n+y,z,Nat.add(e,Nat.add(q,1n)),
    Equal.trans(Nat,1n+y,Nat.add(1n,y),z,{==},N.add_comm(1n,y)),N.add_assoc(e,q,1n))
  Equal.trans(Nat,1n+x,1n+y,Nat.add(e,Nat.add(q,1n)),Equal.cong(Nat,Nat,t => 1n+t,x,y,eq),inc)

def fine_center(+a: Nat,+q: Nat,+e: Nat,+prev: Nat,+b: Nat,ec: {Nat.add(prev,1n) == e : Nat},eq: {Nat.add(a,b) == Nat.add(e,q) : Nat}) ->
    {Nat.add(a,b) == Nat.add(prev,Nat.add(q,1n)) : Nat}:
  +v = Nat.add(Nat.add(prev,1n),q)
  Equal.trans(Nat,Nat.add(a,b),Nat.add(e,q),Nat.add(prev,Nat.add(q,1n)),eq,
    Equal.trans(Nat,Nat.add(e,q),v,Nat.add(prev,Nat.add(q,1n)),
      Equal.cong(Nat,Nat,t => Nat.add(t,q),e,Nat.add(prev,1n),Equal.sym(Nat,Nat.add(prev,1n),e,ec)),
      Equal.trans(Nat,v,Nat.add(Nat.add(prev,q),1n),Nat.add(prev,Nat.add(q,1n)),Add.swapped(prev,1n,q),N.add_assoc(prev,q,1n))))

type Earlier<-e: Nat> is Data:
  Before{prior: Nat,adj: {Nat.add(prior,1n) == e : Nat},positive: N.le(1n,prior),below: N.le(prior,e)}

def earlier(e: Nat,p: N.lt(1n,e)) -> Earlier<e>:
  match e:
    case 0n: Empty.absurd(Earlier<0n>,N.lt_irrefl(0n)(N.lt_of_le_of_lt(0n,1n,0n,{==},p)))
    case 1n: Empty.absurd(Earlier<1n>,N.lt_irrefl(1n)(p))
    case 2n+ +k:
      +v : Nat = 1n+k
      +eq = Equal.trans(Nat,Nat.add(v,1n),1n+Nat.add(v,0n),1n+v,N.add_succ(v,0n),Equal.cong(Nat,Nat,t => 1n+t,Nat.add(v,0n),v,N.add_zero(v)))
      Before{v,eq,N.succ_le_succ(0n,k,N.zero_le(k)),N.le_add_left(v,1n)}

def even_zero(+base: Nat,+half: Nat,+h: U32,twice: {Nat.double(half) == base : Nat}) -> {Grid.even(base,F.W2{h,0}) == True{} : Bool}:
  Equal.trans(Bool,Grid.even(base,F.W2{h,0}),Packed.parity(0),True{},PackedBits.parity(base,half,h,0,twice),{==})

def fine(+base: Nat,+half: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: U32,+m: Nat,+carry: U32,
    +word: {L.pow2(32n) == base : Nat},twice: {Nat.double(half) == base : Nat},room: N.lt(6142n,base),lim_rank: {U32.to_nat(carry) == lim : Nat},
    frac: {Sig.fraction(h) == 0 : U32},+finite: N.lt(U32.to_nat(U.exp_word(h)),2047n),prior: Earlier<U32.to_nat(U.exp_word(h))>,
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    +rank: {Inc.decode(base,F.W2{carry,0}) == Nat.double(m) : Nat},p: N.lt(0n,Nat.double(m)),
    physical: Band.Band<Nat.mul(C,L.pow2(Nat.add(q,1n))),D,Nat.add(52n,a)>,
    side: N.lt(Asym.Point(C,Nat.add(q,1n)),Asym.Center(m,D,a)),inside: Asym.Asymmetric(m,C,D,a,Nat.add(q,1n))) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  Before{+be,+adj,pos,below} = prior
  +e = U32.to_nat(U.exp_word(h))
  Plan.fine(base,lim,C,D,a,Nat.add(q,1n),be,m,h,carry,word,room,lim_rank,frac,finite,adj,pos,
    N.le_trans(be,e,2046n,below,N.le_of_lt_succ(e,2046n,finite)),fine_center(a,q,e,be,1075n,adj,center),
    even_zero(base,half,carry,twice),rank,rank_pos(Inc.decode(base,F.W2{carry,0}),Nat.double(m),rank,p),physical,side,inside)

def coarse(+base: Nat,+half: Nat,+lim: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: U32,+m: Nat,
    word: {L.pow2(32n) == base : Nat},twice: {Nat.double(half) == base : Nat},limit: {L.pow2(21n) == lim : Nat},
    finite: N.lt(U32.to_nat(U.exp_word(h)),2047n),above: N.le(1n,U32.to_nat(U.exp_word(h))),
    center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    +rank: {Inc.decode(base,F.W2{U.sig_word(h),0}) == m : Nat},p: N.lt(0n,m),
    physical: Band.Band<Nat.mul(C,L.pow2(Nat.add(q,1n))),D,Nat.add(52n,1n+a)>,
    side: N.le(Asym.Center(m,D,a),Asym.Point(C,Nat.add(q,1n))),inside: Asym.Asymmetric(m,C,D,a,Nat.add(q,1n))) ->
    Out.Ready<base,lim,Bits.sign(h),C,D,F.F64{h,0}>:
  Plan.coarse(base,lim,C,D,a,Nat.add(q,1n),m,h,word,limit,finite,above,
    coarse_center(a,q,U32.to_nat(U.exp_word(h)),1075n,center),even_zero(base,half,U.sig_word(h),twice),
    rank,rank_pos(Inc.decode(base,F.W2{U.sig_word(h),0}),m,rank,p),physical,side,inside)
