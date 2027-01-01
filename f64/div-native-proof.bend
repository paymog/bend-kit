import Base
import ./f64.bend as F
import ./decimal-nearest-proof.bend as W
import ./decimal-quotient-word-proof.bend as Q
import ./decimal-reader-round-cell-proof.bend as Replay
import ./div-exponent-proof.bend as Exp
import ./div-quotient-band-proof.bend as Band
import ./div-quotient-proof.bend as Quotient
import ./div-restoring-proof.bend as Run
import ./round-forward-ledger-proof.bend as Ledger
import ./decimal-large-shift-proof.bend as Large
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Input<-base: Nat,-s: U32,-source: F.F64,-C: Nat,-D: Nat,-bias: Nat> is Type:
  Input{e: U32,q: F.W4,sticky: Bool,d: Nat,r: Nat,
    ratio: Ledger.Exact(Replay.source(base,q,d,r),d,U32.to_nat(e),C,D,bias),
    positive: N.lt(0n,d),fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    band: Band.Bounds<Q.rank(q,base)>,room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),
    step: {source == F.under(s,e,q,sticky) : F.F64}}

def at(+base: Nat,+scale: Nat,+e: U32,+s: U32,+ma: F.W2,+mb: F.W2,+C: Nat,+D: Nat,+bias: Nat,
    power: {L.pow2(116n) == scale : Nat},a_pos: N.le(1n,W.rank(base,ma)),a_fit: N.lt(W.rank(base,ma),L.pow2(53n)),
    +d_lo: N.le(L.pow2(52n),W.rank(base,mb)),d_fit: N.lt(W.rank(base,mb),L.pow2(53n)),
    +room: N.lt(1n+Nat.add(U32.to_nat(e),127n),base),
    cross: Ledger.Exact(Nat.mul(W.rank(base,ma),scale),W.rank(base,mb),U32.to_nat(e),C,D,bias),res: F.W4 & Bool,
    proof: Run.Output(base,W.rank(base,mb),Nat.mul(W.rank(base,ma),scale),res)) ->
    Input<base,s,F.div.sig.q(s,e,res),C,D,bias>:
  (+q,+sticky) = res
  (+r,(+ledger,+fit,loss)) = proof
  +n = Nat.mul(W.rank(base,ma),scale)
  +d = W.rank(base,mb)
  +rp = Replay.source(base,q,d,r)
  +dp = N.lt_of_lt_of_le(0n,L.pow2(52n),d,Field.pow2_pos(52n),d_lo)
  +eq : {Nat.add(Nat.mul(Q.rank(q,base),W.rank(base,mb)),r) == Nat.mul(W.rank(base,ma),scale) : Nat} = ledger
  +rf : N.lt(r,W.rank(base,mb)) = fit
  +band : Band.Bounds<Q.rank(q,base)> = Band.at(base,ma,mb,q,r,scale,power,eq,a_pos,a_fit,d_lo,d_fit,rf)
  Input{e,q,sticky,d,r,Ledger.rank_at(n,rp,d,U32.to_nat(e),C,D,bias,ledger,cross),dp,fit,loss,band,room,{==}}

def exact(+base: Nat,+half: Nat,+scale: Nat,+ea: U32,+eb: U32,+k: U32,+s: U32,+ma: F.W2,+mb: F.W2,+C: Nat,+D: Nat,+bias: Nat,
    word: {L.pow2(32n) == base : Nat},halfword: {L.pow2(31n) == half : Nat},+power: {L.pow2(116n) == scale : Nat},
    a_pos: N.le(1n,W.rank(base,ma)),+a_fit: N.lt(W.rank(base,ma),L.pow2(53n)),
    +d_lo: N.le(L.pow2(52n),W.rank(base,F.div.norm(k,mb))),+d_fit: N.lt(W.rank(base,F.div.norm(k,mb)),L.pow2(53n)),
    room: N.lt(1n+Nat.add(U32.to_nat(Exp.exponent(ea,eb,k)),127n),base),
    cross: Ledger.Exact(Nat.mul(W.rank(base,ma),scale),W.rank(base,F.div.norm(k,mb)),U32.to_nat(Exp.exponent(ea,eb,k)),C,D,bias)) ->
    Input<base,s,F.div.sig(s,ea,ma,eb,mb,k),C,D,bias>:
  +den = F.div.norm(k,mb)
  at(base,scale,Exp.exponent(ea,eb,k),s,ma,den,C,D,bias,power,a_pos,a_fit,d_lo,d_fit,room,cross,
    F.div.q(ma,den),Quotient.exact(base,half,scale,ma,den,word,halfword,power,a_fit,d_lo,d_fit))
