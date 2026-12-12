import Base
import ./f64.bend as F
import ./decimal-reader-right-midpoint-proof.bend as Mid
import ./decimal-reader-grid-adapter-proof.bend as Grid
import ./decimal-reader-binade-proof.bend as Band
import ./decimal-reader-native-binade-proof.bend as Native
import ./decimal-reader-binade-exponent-proof.bend as Index
import ./decimal-reader-grid-transport-proof.bend as Transport
import ./decimal-reader-midpoint-band-proof.bend as MidBand
import ./decimal-reader-boundary-proof.bend as Boundary
import ./decimal-reader-grid-proof.bend as Pos
import ./decimal-retained-proof.bend as Round
import ./decimal-reader-cell-proof.bend as Cell
import ./round-increment-proof.bend as Inc
import ../lemmas/perfect.bend as Perfect
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Position<-C: Nat,-D: Nat,-a: Nat,-q: Nat,-be: Nat> is Type:
  Normal{band: Band.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(52n,a)>,above_floor: N.le(1n,be)}
  Floor{minimum: {be == 1n : Nat},upper: N.lt(Nat.mul(C,L.pow2(q)),Band.edge(D,Nat.add(53n,a)))}

type GridPlan<-base: Nat,-lim: Nat,-s: U32,-C: Nat,-D: Nat,-goal: F.F64> is Type:
  GridPlan{target: F.W2,a: Nat,q: Nat,be: Nat,
    center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    cell: Mid.NormalCell(Grid.even(base,target),Inc.decode(base,target),C,D,a,q),
    position: Position<C,D,a,q,be>,
    finite: N.le(be,2046n),
    emit: @+e: U32 -> {U32.to_nat(e) == Nat.add(4096n,be) : Nat} -> {Grid.packed(base,lim,s,e,target) == goal : F.F64}}

def upper_from_cell(+even: Bool,+m: Nat,+n: Nat,+D: Nat,+a: Nat,+h: Nat,+cap: Nat,
    power: {L.pow2(h) == cap : Nat},dp: N.lt(0n,Band.edge(D,a)),
    room: N.lt(m,cap),proof: Cell.Cell(even,m,Nat.double(n),Band.edge(D,a))) -> N.lt(n,Band.edge(D,Nat.add(h,a))):
  (lower,upper) = proof
  +d = Band.edge(D,a)
  +lim = Band.edge(D,Nat.add(h,a))
  +at = Boundary.interior_hi(cap,m,Nat.double(n),d,dp,room,Cell.weak(even,Nat.double(n),Cell.midpoint(m,d),upper))
  Perfect.lt_dd(n,lim,(%MidBand.center(h,a,D) : N.lt(Nat.double(n),_); %Equal.sym(Nat,L.pow2(h),cap,power) : N.lt(Nat.double(n),Cell.center(_,d)); at))

def upper(+even: Bool,+m: Nat,+C: Nat,+D: Nat,+a: Nat,+q: Nat,+h: Nat,+cap: Nat,
    power: {L.pow2(h) == cap : Nat},Dp: N.lt(0n,D),
    room: N.lt(m,cap),inside: Mid.NormalCell(even,m,C,D,a,q)) -> N.lt(Nat.mul(C,L.pow2(q)),Band.edge(D,Nat.add(h,a))):
  +n = Nat.mul(C,L.pow2(q))
  +d = Band.edge(D,a)
  +dp = Pos.mul_pos(L.pow2(a),D,Field.pow2_pos(a),Dp)
  upper_from_cell(even,m,n,D,a,h,cap,power,dp,room,
    Transport.regular(even,m,n,d,Native.point_sigma(even,2n,1n,m,C,D,a,q,inside)))

def normal_index(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+a: Nat,+be: Nat,+t: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),center: {Nat.add(a,1075n) == Nat.add(be,q) : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    native: Band.Band<n,d,t>,physical: Band.Band<Nat.mul(C,L.pow2(q)),D,Nat.add(52n,a)>) -> {Nat.add(t,x) == Nat.add(be,4212n) : Nat}:
  Index.unbiased(t,x,q,a,52n,5235n,1075n,be,4212n,center,{==},Native.at_norm(n,d,x,q,C,D,5235n,t,Nat.add(52n,a),dp,Dp,ratio,native,physical))

def below_edge(fits: Bool,+n: Nat,+d: Nat,+a: Nat,+b: Nat,test: {Nat.is_lt(a,b) == fits : Bool},
    lo: N.le(Band.edge(d,a),n),hi: N.lt(n,Band.edge(d,b))) -> N.lt(a,b):
  match fits:
    case True{}: test
    case False{}:
      +l = Band.edge(d,a)
      +r = Band.edge(d,b)
      +le = Band.edge_order(d,b,a,N.le_of_not_lt(a,b,test))
      Empty.absurd(N.lt(a,b),N.lt_irrefl(n)(N.lt_of_lt_of_le(n,r,n,hi,N.le_trans(r,l,n,le,lo))))

def from_floor_band(+n: Nat,+d: Nat,+a: Nat,+b: Nat,band: Band.Band<n,d,a>,hi: N.lt(n,Band.edge(d,b))) -> N.lt(a,b):
  Band.Band{lo,unused} = band
  below_edge(Nat.is_lt(a,b),n,d,a,b,{==},lo,hi)

def floor_measured(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+a: Nat,+t: Nat,
    dp: N.lt(0n,d),Dp: N.lt(0n,D),ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    native: Band.Band<n,d,t>,physical: N.lt(Nat.mul(C,L.pow2(q)),Band.edge(D,Nat.add(53n,a)))) ->
    N.lt(Nat.add(t,Nat.add(x,q)),Nat.add(Nat.add(53n,a),5235n)):
  +scale = Nat.add(x,q)
  +lo = Nat.add(t,scale)
  +hi = Nat.add(Nat.add(53n,a),5235n)
  +p = Nat.mul(n,L.pow2(scale))
  +num = Nat.mul(p,D)
  +den = Nat.mul(d,D)
  +c = Nat.mul(C,L.pow2(q))
  +cp = Nat.mul(c,L.pow2(5235n))
  +before = Band.edge(D,Nat.add(53n,a))
  +high : N.lt(num,Band.edge(den,hi)) = (
    %Equal.sym(Nat,num,Nat.mul(cp,d),Native.cross_after(n,d,x,q,C,D,5235n,ratio)) : N.lt(_,Band.edge(den,hi));
    %Equal.sym(Nat,den,Nat.mul(D,d),N.mul_comm(d,D)) : N.lt(Nat.mul(cp,d),Band.edge(_,hi));
    %Equal.sym(Nat,Band.edge(Nat.mul(D,d),hi),Nat.mul(Band.edge(D,hi),d),Band.scaled_edge(D,hi,d)) : N.lt(Nat.mul(cp,d),_);
    %Equal.sym(Nat,Band.edge(D,hi),Nat.mul(before,L.pow2(5235n)),Band.shift_edge(D,Nat.add(53n,a),5235n)) : N.lt(Nat.mul(cp,d),Nat.mul(_,d));
    Round.scale_strict(cp,Nat.mul(before,L.pow2(5235n)),d,dp,Round.scale_strict(c,before,L.pow2(5235n),Field.pow2_pos(5235n),physical)))
  from_floor_band(num,den,lo,hi,Band.scaled(p,d,lo,D,Dp,Band.shifted(n,d,t,scale,native)),high)


def floor_index(+n: Nat,+d: Nat,+x: Nat,+q: Nat,+C: Nat,+D: Nat,+a: Nat,+t: Nat,dp: N.lt(0n,d),Dp: N.lt(0n,D),
    center: {Nat.add(a,1075n) == Nat.add(1n,q) : Nat},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(x)),D) == Nat.mul(C,Nat.mul(d,L.pow2(5235n))) : Nat},
    native: Band.Band<n,d,t>,physical: N.lt(Nat.mul(C,L.pow2(q)),Band.edge(D,Nat.add(53n,a)))) -> N.le(Nat.add(t,x),4213n):
  +s = Nat.add(t,x)
  +v = Nat.add(s,q)
  +max = Nat.add(4213n,q)
  +p = Nat.add(t,Nat.add(x,q))
  +bound = Index.offset_sum(a,53n,1075n,5235n,1n,q,4213n,center,{==})
  +lt : N.lt(v,1n+max) = (%Equal.sym(Nat,v,p,N.add_assoc(t,x,q)) : N.lt(_,1n+max); %bound : N.lt(p,_); floor_measured(n,d,x,q,C,D,a,t,dp,Dp,ratio,native,physical))
  %N.add_sub_cancel(s,q) : N.le(_,4213n)
  %N.add_sub_cancel(4213n,q) : N.le(Nat.sub(v,q),_)
  N.sub_le_sub_right(v,max,N.le_of_lt_succ(v,max,lt),q)
