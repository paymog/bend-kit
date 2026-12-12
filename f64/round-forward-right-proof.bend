import Base
import ./f64.bend as F
import ./decimal-reader-right-route-proof.bend as Route
import ./decimal-right-shift-proof.bend as Shift
import ./decimal-restoring-proof.bend as Restore
import ./decimal-reader-right-proof.bend as Right
import ./decimal-reader-residue-proof.bend as Residue
import ./decimal-quotient-word-proof.bend as W
import ./decimal-large-shift-proof.bend as Large
import ./decimal-estimate-room-proof.bend as Pow
import ./decimal-limb-proof.bend as Big
import ./round-remainder-proof.bend as Rem
import ./decimal-cache-product-interval-proof.bend as Cast
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def floor_lower(v: Bool,+q: Nat,+n: Nat,+r: Nat,+min: Nat,+span: Nat,seen: {Nat.is_lt(q,min) == v : Bool},
    balance: {Nat.add(Nat.mul(q,span),r) == n : Nat},fit: N.lt(r,span),lo: N.le(Nat.mul(min,span),n)) -> N.le(min,q):
  match v:
    case False{}: N.le_of_not_lt(q,min,seen)
    case True{}:
      +lt = Rem.rem_lt(span,q,r,min,seen,fit)
      Empty.absurd(N.le(min,q),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,Nat.mul(min,span),n,(%balance : N.lt(_,Nat.mul(min,span)); lt),lo)))

type Rounded<-base: Nat,-limit: Nat,-s: U32,-e: U32,-w: F.W4,-sticky: Bool,-d: Nat,-r: Nat> is Type:
  Rounded{out: U32,q: F.W4,lost: Bool,den: Nat,remainder: Nat,k: Nat,
    exponent: {U32.to_nat(out) == Nat.add(U32.to_nat(e),k) : Nat},den_scale: {den == Nat.mul(L.pow2(k),d) : Nat},
    exponent_room: N.lt(1n+U32.to_nat(out),base),
    balance: {Nat.add(Nat.mul(W.rank(q,base),den),remainder) == Nat.add(Nat.mul(W.rank(w,base),d),r) : Nat},
    loss: {Bool.or(sticky,lost) == Nat.is_lt(0n,remainder) : Bool},fit: N.lt(remainder,den),positive: N.lt(0n,den),
    lo: N.le(L.pow2(116n),W.rank(q,base)),hi: N.lt(W.rank(q,base),limit),
    step: {F.under(s,e,w,sticky) == F.round.go(s,out,q,Bool.or(sticky,lost)) : F.F64}}

def finished(+base: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+a: U32,+k: Nat,+q: F.W4,+lost: Bool,
    e_rank: {U32.to_nat(U32.add(e,a)) == Nat.add(U32.to_nat(e),k) : Nat},room: N.lt(1n+U32.to_nat(U32.add(e,a)),base),dp: N.lt(0n,d),
    lo: N.le(L.pow2(116n),W.rank(q,base)),hi: N.lt(W.rank(q,base),limit),
    step: {F.under(s,e,w,sticky) == F.round.go(s,U32.add(e,a),q,Bool.or(sticky,lost)) : F.F64},
    residue: Residue.Shift<W.rank(q,base),W.rank(w,base),L.pow2(k),d,r,sticky,lost>) -> Rounded<base,limit,s,e,w,sticky,d,r>:
  Residue.Shift{rem,bal,fit,loss} = residue
  +z = L.pow2(k)
  Rounded{U32.add(e,a),q,lost,Nat.mul(z,d),rem,k,e_rank,{==},room,bal,loss,fit,Large.product_positive(z,d,Field.pow2_pos(k),dp),lo,hi,step}

def shifted(+base: Nat,+limit: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+a: U32,+k: Nat,
    e_rank: {U32.to_nat(U32.add(e,a)) == Nat.add(U32.to_nat(e),k) : Nat},room: N.lt(1n+U32.to_nat(U32.add(e,a)),base),
    +dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    lo: N.le(Nat.mul(L.pow2(116n),L.pow2(k)),W.rank(w,base)),hi: N.lt(W.rank(w,base),Nat.mul(limit,L.pow2(k))),
    out: F.W4 & Bool,enter: {F.under(s,e,w,sticky) == F.norm.right.pair(s,U32.add(e,a),sticky,out) : F.F64},
    proof: Restore.Restored(base,W.rank(w,base),L.pow2(k),out)) -> Rounded<base,limit,s,e,w,sticky,d,r>:
  (+q,+lost) = out
  (+j,+bal,+jf,jl) = proof
  +y = W.rank(q,base)
  +x = W.rank(w,base)
  +z = L.pow2(k)
  +low = floor_lower(Nat.is_lt(y,L.pow2(116n)),y,x,j,L.pow2(116n),z,{==},bal,jf,lo)
  +high = Right.floor_bound(y,x,j,limit,z,bal,hi)
  finished(base,limit,s,e,w,sticky,d,r,a,k,q,lost,e_rank,room,dp,low,high,enter,
    Residue.shifted(y,x,z,d,r,j,sticky,lost,bal,jf,fit,dp,jl,loss))

def exact(+base: Nat,+limit: Nat,+s: U32,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,
    +word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),dp: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    power: {L.pow2(117n) == limit : Nat},+room: N.lt(1n+Nat.add(U32.to_nat(e),U32.to_nat(Route.amount(top))),base),
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},pos: N.lt(0n,W.rank(w,base)),
    route: {U32.is_lt(e,4097) == False{} : Bool},+right: {U32.is_gt(top,116) == True{} : Bool},
    lo: N.le(L.pow2(U32.to_nat(top)),W.rank(w,base)),hi: N.lt(W.rank(w,base),L.pow2(1n+U32.to_nat(top)))) ->
    Rounded<base,limit,s,e,w,sticky,d,r>:
  +a = Route.amount(top)
  +k = U32.to_nat(a)
  +n = U32.to_nat(top)
  +x = W.rank(w,base)
  +z = L.pow2(k)
  +span = Route.width(top,N.le_of_lt(116n,n,Route.greater(top,116,right)))
  +sum = Nat.add(U32.to_nat(e),k)
  +fits = N.lt_trans(sum,1n+sum,base,N.lt_succ_self(sum),room)
  +exp = L.u32_add_nat(e,a,Big.below_word(sum,base,word,fits))
  +carry_room : N.lt(1n+U32.to_nat(U32.add(e,a)),base) = (%Equal.sym(Nat,U32.to_nat(U32.add(e,a)),sum,exp) : N.lt(1n+_,base); room)
  +power_low = Pow.split_power(116n,k,n,Equal.trans(Nat,Nat.add(116n,k),Nat.add(k,116n),n,N.add_comm(116n,k),span))
  +low = Cast.le_left_at(Nat.mul(L.pow2(116n),z),L.pow2(n),x,power_low,lo)
  +high = Route.upper_bound(x,n,k,116n,limit,span,power,hi)
  shifted(base,limit,s,e,w,sticky,d,r,a,k,exp,carry_room,dp,fit,loss,low,high,F.W4.shr(w,a),
    Route.enter(s,e,top,w,sticky,route,Route.word_nz(base,w,bp,pos),head,right),
    Shift.exact(base,a,w,word,(%word : N.lt(0n,_); Field.pow2_pos(32n))))
