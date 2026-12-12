import Base
import ./f64.bend as F
import ./add-native-align-proof.bend as Align
import ./add-aligned-proof.bend as A
import ./add-dyadic-proof.bend as D
import ./add-ordered-proof.bend as Ordered
import ./add-replay-ledger-proof.bend as Replay
import ./add-sticky-gap-proof.bend as Gap
import ./add-sticky-band-proof.bend as Band
import ./add-normalize-proof.bend as Norm
import ./decimal-printer-offset-proof.bend as Offset
import ./decimal-nearest-proof.bend as W2
import ./decimal-quotient-word-proof.bend as W4
import ./decimal-fast-floor-proof.bend as Cast
import ./round-forward-ledger-proof.bend as Ledger
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Finite<-base: Nat,-cap: Nat,-s: U32,-source: F.F64,-C: Nat,-bias: Nat> is Type:
  Cancelled{zero: {C == 0n : Nat},packed: {source == F.F64{0,0} : F.F64}}
  Nonzero{positive: N.lt(0n,C),rounding: Ledger.Normalized<base,cap,s,source,C,L.pow2(bias),bias>}

type Leading<-a: Nat,-m: Nat> is Data:
  Leading{room: N.le(Nat.add(L.pow2(115n),m),a)}

def leading(+a: Nat,+m: Nat,p: Leading<a,m>) -> N.le(Nat.add(L.pow2(115n),m),a):
  Leading{room} = p
  room

def sticky_gap(+base: Nat,+same: Bool,+ea: U32,+eb: U32,+a: Nat,+b: Nat,+m: Nat,+k: Nat,+q: Nat,+r: Nat,
    +block: {L.pow2(64n) == Nat.mul(base,base) : Nat},+pack: {Nat.mul(m,Nat.mul(base,base)) == b : Nat},
    +order: N.le(b,Nat.mul(a,L.pow2(k))),+fit: N.lt(r,L.pow2(k)),+exact: {Nat.add(Nat.mul(q,L.pow2(k)),r) == A.target(same,a,b,L.pow2(k)) : Nat},
    loss: N.lt(0n,r),eb_min: N.le(4097n,U32.to_nat(eb)),
    +align: {Nat.add(k,U32.to_nat(eb)) == U32.to_nat(ea) : Nat},dominant: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> Leading<a,m>) ->
    N.le(L.pow2(115n),q) & N.lt(4097n,U32.to_nat(ea)):
  +small = U32.to_nat(eb)
  +large = U32.to_nat(ea)
  +wide = Gap.at(Nat.is_lt(64n,k),same,a,m,b,Nat.mul(base,base),k,q,r,{==},block,pack,order,fit,exact,loss)
  +plus = N.add_lt_add_right(0n,k,small,N.lt_trans(0n,64n,k,{==},wide))
  +lt = Cast.lt_right_at(small,Nat.add(k,small),large,align,plus)
  (Band.lower_rank(same,a,b,q,r,m,Nat.mul(base,base),L.pow2(115n),k,block,pack,wide,leading(a,m,dominant(lt)),fit,exact),N.lt_of_le_of_lt(4097n,small,large,eb_min,lt))

def from_pending(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+same: Bool,+s: U32,+ea: U32,+eb: U32,+a: Nat,+b: Nat,+m: Nat,+k: Nat,+w: F.W4,+r: Nat,+sticky: Bool,+C: Nat,+bias: Nat,
    shape: Norm.Shape<base,lim,cap,half>,ea_min: N.le(4097n,U32.to_nat(ea)),eb_min: N.le(4097n,U32.to_nat(eb)),room: N.lt(1n+Nat.add(U32.to_nat(ea),127n),base),
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},pack: {Nat.mul(m,Nat.mul(base,base)) == b : Nat},order: N.le(b,Nat.mul(a,L.pow2(k))),
    +at: {Nat.add(k,U32.to_nat(eb)) == U32.to_nat(ea) : Nat},dominant: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> Leading<a,m>,
    +pos: N.lt(0n,W4.rank(w,base)),+fit: N.lt(r,L.pow2(k)),+loss: {sticky == Nat.is_lt(0n,r) : Bool},
    +exact: {Nat.add(Nat.mul(W4.rank(w,base),L.pow2(k)),r) == A.target(same,a,b,L.pow2(k)) : Nat},
    +value: {Nat.mul(A.target(same,a,b,L.pow2(k)),L.pow2(U32.to_nat(eb))) == C : Nat}) ->
    Finite<base,cap,s,F.norm.go(F.Norm{s,ea,w,sticky}),C,bias>:
  +q = W4.rank(w,base)
  +d = L.pow2(k)
  +dp = Field.pow2_pos(k)
  +T = A.target(same,a,b,d)
  Nonzero{Replay.positive(q,r,d,U32.to_nat(eb),T,C,pos,dp,exact,value),
    Norm.exact(base,lim,cap,half,s,ea,w,sticky,d,r,C,L.pow2(bias),bias,shape,ea_min,room,dp,fit,loss,pos,
      Replay.scale_ledger(q,r,k,U32.to_nat(ea),U32.to_nat(eb),T,C,bias,at,exact,value),
      state => sticky_gap(base,same,ea,eb,a,b,m,k,q,r,block,pack,order,fit,exact,
        Equal.trans(Bool,Nat.is_lt(0n,r),sticky,True{},Equal.sym(Bool,sticky,Nat.is_lt(0n,r),loss),state),eb_min,at,dominant))}

def aligned(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+same: Bool,+s: U32,+ea: U32,+eb: U32,+a: Nat,+b: Nat,+m: Nat,+k: Nat,+source: F.F64,+C: Nat,+bias: Nat,
    shape: Norm.Shape<base,lim,cap,half>,ea_min: N.le(4097n,U32.to_nat(ea)),eb_min: N.le(4097n,U32.to_nat(eb)),room: N.lt(1n+Nat.add(U32.to_nat(ea),127n),base),
    block: {L.pow2(64n) == Nat.mul(base,base) : Nat},pack: {Nat.mul(m,Nat.mul(base,base)) == b : Nat},order: N.le(b,Nat.mul(a,L.pow2(k))),
    at: {Nat.add(k,U32.to_nat(eb)) == U32.to_nat(ea) : Nat},dominant: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> Leading<a,m>,
    value: {Nat.mul(A.target(same,a,b,L.pow2(k)),L.pow2(U32.to_nat(eb))) == C : Nat},
    proof: A.Aligned<base,s,ea,L.pow2(k),A.target(same,a,b,L.pow2(k)),source>) -> Finite<base,cap,s,source,C,bias>:
  match proof:
    case A.Cancelled{zero,native}:
      +T = A.target(same,a,b,L.pow2(k))
      +p = L.pow2(U32.to_nat(eb))
      Cancelled{Equal.trans(Nat,C,Nat.mul(T,p),0n,Equal.sym(Nat,Nat.mul(T,p),C,value),Equal.cong(Nat,Nat,t => Nat.mul(t,p),T,0n,zero)),native}
    case A.Pending{+w,+r,+sticky,pos,fit,loss,exact,native}:
      %Equal.sym(F.F64,source,F.norm.go(F.Norm{s,ea,w,sticky}),native) : Finite<base,cap,s,_,C,bias>
      from_pending(base,lim,cap,half,same,s,ea,eb,a,b,m,k,w,r,sticky,C,bias,
        shape,ea_min,eb_min,room,block,pack,order,at,dominant,pos,fit,loss,exact,value)

def exact(+base: Nat,+lim: Nat,+cap: Nat,+half: Nat,+maximum: Nat,+same: Bool,+s: U32,+ea: U32,+eb: U32,+ma: F.W2,+mb: F.W2,+bias: Nat,
    shape: Norm.Shape<base,lim,cap,half>,radix: Ordered.Radix<base,maximum>,block: {L.pow2(64n) == Nat.mul(base,base) : Nat},
    +ea_min: N.le(4097n,U32.to_nat(ea)),eb_min: N.le(4097n,U32.to_nat(eb)),room: N.lt(1n+Nat.add(U32.to_nat(ea),127n),base),
    +exps: N.le(U32.to_nat(eb),U32.to_nat(ea)),first: N.lt(0n,W2.rank(base,ma)),high: N.lt(W2.rank(base,ma),maximum),low: N.lt(W2.rank(base,mb),maximum),
    +order: N.le(Nat.mul(W2.rank(base,mb),L.pow2(U32.to_nat(eb))),Nat.mul(W2.rank(base,ma),L.pow2(U32.to_nat(ea)))),
    dominant: N.lt(U32.to_nat(eb),U32.to_nat(ea)) -> Leading<W4.rank(Align.extend(ma),base),W2.rank(base,mb)>) ->
    Finite<base,cap,s,F.add.de(same,s,ea,ma,U32.sub(ea,eb),mb),D.combine(same,Nat.mul(W4.rank(Align.extend(ma),base),L.pow2(U32.to_nat(ea))),Nat.mul(W4.rank(Align.extend(mb),base),L.pow2(U32.to_nat(eb)))),bias>:
  +x = U32.to_nat(ea)
  +y = U32.to_nat(eb)
  +k = U32.to_nat(U32.sub(ea,eb))
  +a = W4.rank(Align.extend(ma),base)
  +b = W4.rank(Align.extend(mb),base)
  +u = Nat.mul(a,L.pow2(x))
  +v = Nat.mul(b,L.pow2(y))
  +at = Offset.difference(ea,eb,exps)
  +scaled = Ordered.scale_order(base,x,y,ma,mb,order)
  +rank = Align.extended(base,mb)
  aligned(base,lim,cap,half,same,s,ea,eb,a,b,W2.rank(base,mb),k,F.add.de(same,s,ea,ma,U32.sub(ea,eb),mb),D.combine(same,u,v),bias,
    shape,ea_min,eb_min,room,block,Equal.sym(Nat,b,Nat.mul(W2.rank(base,mb),Nat.mul(base,base)),rank),
    D.ordered(a,b,x,y,k,at,scaled),at,dominant,D.exact(same,a,b,ea,eb,exps,scaled),
    Ordered.exact(base,maximum,same,s,ea,eb,ma,mb,radix,exps,first,high,low,order))
