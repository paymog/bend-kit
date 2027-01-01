import Base
import ./f64.bend as F
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-right-route-proof.bend as Right
import ./decimal-reader-binade-proof.bend as Binade
import ./decimal-reader-native-binade-proof.bend as Physical
import ./decimal-reader-binade-exponent-proof.bend as Exp
import ./decimal-reader-grid-index-proof.bend as Index
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-grid-transport-proof.bend as Mid
import ./decimal-reader-target-proof.bend as Target
import ./decimal-reader-repack-proof.bend as Bits
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-grid-proof.bend as G
import ./decimal-reader-cell-proof.bend as R
import ./decimal-neighbors-proof.bend as Neighbor
import ./round-increment-proof.bend as Inc
import ./round-unit-add-proof.bend as U
import ./decimal-quotient-word-proof.bend as Word
import ../bits/field-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def NormalCell(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat) -> Type:
  Neighbor.Contains(even,Nat.mul(Nat.mul(m,2n),Binade.edge(D,a)),Nat.mul(2n,L.pow2(q)),Binade.edge(D,a),Nat.mul(1n,Binade.edge(D,a)),C)

def with_rank(+base: Nat,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+bound: Nat,+x: Nat,+k: Nat,+n: Nat,+d: Nat,+w: F.W2,
    rank: {Inc.decode(base,w) == m : Nat},dp: N.lt(0n,d),Dp: N.lt(0n,D),
    eq: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bound))) : Nat},powers: {Nat.add(a,bound) == Nat.add(k,Nat.add(x,q)) : Nat},
    proof: NormalCell(Grid.even(base,w),m,C,D,a,q)) -> Grid.cell_at(base,w,n,Binade.edge(d,k)):
  +even = Grid.even(base,w)
  +A = L.pow2(a)
  +Q = L.pow2(q)
  +X = L.pow2(x)
  +P = L.pow2(bound)
  +K = L.pow2(k)
  +denom = Binade.edge(d,k)
  +hd = Nat.mul(X,D)
  +src = Nat.mul(Nat.mul(n,X),D)
  +dst = Nat.mul(C,Nat.mul(d,P))
  +cross = Equal.trans(Nat,dst,src,Nat.mul(n,hd),Equal.sym(Nat,src,dst,eq),N.mul_assoc(n,X,D))
  %Equal.sym(Nat,Inc.decode(base,w),m,rank) : R.Cell(even,_,Nat.double(n),denom)
  Mid.regular(even,m,n,denom,Mid.aligned(even,m,2n,1n,A,Q,C,D,n,d,P,X,K,
    G.mul_pos(d,P,dp,W.pow2_pos(bound)),G.mul_pos(hd,Q,G.mul_pos(X,D,W.pow2_pos(x),Dp),W.pow2_pos(q)),
    cross,Mid.powered(a,bound,k,x,q,powers),proof))

def scale_eq(+a: Nat,+q: Nat,+x: Nat,+k: Nat,+be: Nat,+out: Nat,
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},exp: {out == Nat.add(4096n,be) : Nat},stride: {Nat.add(k,x) == Nat.add(64n,out) : Nat}) ->
    {Nat.add(a,5235n) == Nat.add(k,Nat.add(x,q)) : Nat}:
  Exp.matching_step(a,5235n,1075n,4160n,be,q,k,x,{==},center,
    Equal.trans(Nat,Nat.add(k,x),Nat.add(64n,out),Nat.add(4160n,be),stride,
      Equal.cong(Nat,Nat,t => Nat.add(64n,t),out,Nat.add(4096n,be),exp)))

def exponent(+e: U32,+top: U32,+be: Nat,+cap: Nat,
    word: {L.pow2(32n) == cap : Nat},room: N.lt(Nat.add(U32.to_nat(e),U32.to_nat(Right.amount(top))),cap),
    shift: {Nat.add(U32.to_nat(Right.amount(top)),116n) == U32.to_nat(top) : Nat},
    band: {Nat.add(U32.to_nat(top),U32.to_nat(e)) == Nat.add(be,4212n) : Nat}) ->
    {U32.to_nat(U32.add(e,Right.amount(top))) == Nat.add(4096n,be) : Nat}:
  +x = U32.to_nat(e)
  +t = U32.to_nat(top)
  +sh = Right.amount(top)
  +k = U32.to_nat(sh)
  +z = Nat.add(4096n,be)
  +swapped = Equal.trans(Nat,Nat.add(t,x),Nat.add(be,4212n),Nat.add(116n,z),band,N.add_comm(be,4212n))
  Equal.trans(Nat,U32.to_nat(U32.add(e,sh)),Nat.add(x,k),z,Align.add_width(e,sh,x,k,cap,word,{==},{==},room),
    Exp.right_exact(x,t,z,k,116n,shift,swapped))

def exact(+base: Nat,+half: Nat,+lim: Nat,+e: U32,+top: U32,+w: F.W4,+sticky: Bool,+d: Nat,+r: Nat,+n: Nat,+h: U32,+l: U32,
    +C: Nat,+D: Nat,+a: Nat,+q: Nat,
    constants: Normal.Constants<base,half,lim>,+word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),+dp: N.lt(0n,d),+Dp: N.lt(0n,D),
    power: {L.pow2(117n) == Nat.mul(lim,Nat.mul(Nat.mul(base,base),base)) : Nat},square: {L.pow2(64n) == Nat.mul(base,base) : Nat},limit: {L.pow2(21n) == lim : Nat},
    head: {F.W4.msb(w) == Some{top} : Maybe<&2,U32>},+pos: N.lt(0n,Word.rank(w,base)),lo: N.le(L.pow2(U32.to_nat(top)),Word.rank(w,base)),+hi: N.lt(Word.rank(w,base),L.pow2(1n+U32.to_nat(top))),
    route: {U32.is_lt(e,4097) == False{} : Bool},+right: {U32.is_gt(top,116) == True{} : Bool},+fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +room: N.lt(Nat.add(U32.to_nat(e),U32.to_nat(Right.amount(top))),base),+balance: {Nat.add(Nat.mul(Word.rank(w,base),d),r) == n : Nat},
    efin: N.lt(U32.to_nat(U.exp_word(h)),U32.to_nat(2047)),+center: {Nat.add(a,1075n) == Nat.add(U32.to_nat(U.exp_word(h)),q) : Nat},
    lower: N.lt(L.pow2(52n),Inc.decode(base,F.W2{U.sig_word(h),l})),upper: N.lt(Inc.decode(base,F.W2{U.sig_word(h),l}),L.pow2(53n)),
    +cross: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    proof: NormalCell(Grid.even(base,F.W2{U.sig_word(h),l}),Inc.decode(base,F.W2{U.sig_word(h),l}),C,D,a,q)) -> {F.under(Bits.sign(h),e,w,sticky) == F.F64{h,l} : F.F64}:
  (+inside_lo,+inside_hi) = proof
  +s = Bits.sign(h)
  +target : F.W2 = F.W2{U.sig_word(h),l}
  +m = Inc.decode(base,target)
  +be = U32.to_nat(U.exp_word(h))
  +x = U32.to_nat(e)
  +t = U32.to_nat(top)
  +sh = Right.amount(top)
  +k = Nat.add(64n,U32.to_nat(sh))
  +out = U32.add(e,sh)
  +native = Binade.floor_band(Word.rank(w,base),n,d,r,t,balance,lo,hi,fit)
  +ideal = Physical.interior(Grid.even(base,target),m,C,D,a,q,52n,Dp,lower,upper,(inside_lo,inside_hi))
  +both = Physical.at_norm(n,d,x,q,C,D,5235n,t,Nat.add(52n,a),dp,Dp,cross,native,ideal)
  +index = Exp.unbiased(t,x,q,a,52n,5235n,1075n,be,4212n,center,{==},both)
  +adj = exponent(e,top,be,base,word,room,Right.width(top,N.le_of_lt(116n,t,Right.greater(top,116,right))),index)
  +eq = scale_eq(a,q,x,k,be,U32.to_nat(out),center,adj,Index.right(e,sh,base,word,room))
  +goal : F.F64 = F.F64{h,l}
  Right.exact(base,half,lim,s,e,top,w,sticky,d,r,goal,constants,word,half_pos,dp,power,head,pos,hi,route,right,fit,loss,
    Grid.right(base,lim,s,out,U32.to_nat(sh),Word.rank(w,base),d,r,goal,n,target,square,balance,
      with_rank(base,m,C,D,a,q,5235n,x,k,n,d,target,{==},dp,Dp,cross,eq,(inside_lo,inside_hi)),Target.normal(base,lim,out,h,l,word,limit,efin,adj)))
