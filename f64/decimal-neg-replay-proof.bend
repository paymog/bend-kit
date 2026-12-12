import Base
import ./f64.bend as F
import ./decimal-alignment-proof.bend as A
import ./decimal-quotient-top-proof.bend as Q
import ./decimal-quotient-word-proof.bend as W
import ./decimal-limb-proof.bend as Big
import ./decimal-retained-proof.bend as Normal
import ./decimal-subnormal-route-proof.bend as Sub
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def power_at(+from: Nat,+to: Nat,+n: Nat,eq: {from == to : Nat},power: {L.pow2(from) == n : Nat}) -> {L.pow2(to) == n : Nat}:
  %eq : {L.pow2(_) == n : Nat}
  power

def word_top_at(+wb: Nat,+w: F.W4,+k: Nat,+word: {L.pow2(32n) == wb : Nat},small: N.le(8n,wb),
    low: N.le(L.pow2(k),W.rank(w,wb)),high: N.lt(W.rank(w,wb),L.pow2(2n+k)),
    lp: {L.pow2(k) == Nat.mul(2n,Nat.mul(wb,wb)) : Nat},hp: {L.pow2(2n+k) == Nat.mul(8n,Nat.mul(wb,wb)) : Nat}) -> Q.Top<w>:
  Q.window_words(wb,w,word,small,
    (%lp : N.le(_,W.rank(w,wb)); low),
    (%hp : N.lt(W.rank(w,wb),_); high))

def top_power(+m: Nat,+k: Nat,+wb: Nat,+factor: Nat,word: {L.pow2(32n) == wb : Nat},
    at: {Nat.add(m,Nat.add(32n,32n)) == k : Nat},small: {L.pow2(m) == factor : Nat}) ->
    {L.pow2(k) == Nat.mul(factor,Nat.mul(wb,wb)) : Nat}:
  %small : {L.pow2(k) == Nat.mul(_,Nat.mul(wb,wb)) : Nat}
  power_at(Nat.add(m,Nat.add(32n,32n)),k,Nat.mul(L.pow2(m),Nat.mul(wb,wb)),at,Q.power_product(m,32n,wb,word))

def word_top(+wb: Nat,+w: F.W4,+word: {L.pow2(32n) == wb : Nat},low: N.le(L.pow2(65n),W.rank(w,wb)),high: N.lt(W.rank(w,wb),L.pow2(2n+65n))) -> Q.Top<w>:
  word_top_at(wb,w,65n,word,(%word : N.le(8n,_); N.le_of_lt(8n,L.pow2(32n),L.u32_to_nat_lt(8))),low,high,
    top_power(1n,65n,wb,2n,word,{==},{==}),
    top_power(3n,2n+65n,wb,8n,word,{==},{==}))

type Rounding<-wb: Nat,-s: U32,-e: U32,-q: F.W4,-sticky: Bool> is Type:
  ShiftedRound{proof: Sub.RoundedUnder<wb,L.pow2(U32.to_nat(21)),s,e,q,sticky>}
  DirectRound{proof: Normal.Normalized<wb,L.pow2(U32.to_nat(21)),F.under(s,e,q,sticky),s,q,sticky,e>}

def route(low: Bool,+wb: Nat,+s: U32,+e: U32,+q: F.W4,+sticky: Bool,+word: {L.pow2(32n) == wb : Nat},head: Q.Top<q>,
    test: {U32.is_lt(e,4097) == low : Bool}) -> Rounding<wb,s,e,q,sticky>:
  match low:
    case True{}: ShiftedRound{Sub.reader(wb,s,e,q,sticky,word,test,(%word : N.lt(0n,_); Field.pow2_pos(32n)),head)}
    case False{}: DirectRound{Normal.reader_under(wb,s,e,q,sticky,word,head,test)}

type Divided<-wb: Nat,-s: U32,-e: U32,-target: Nat,-den: Nat,-source: F.F64> is Type:
  Divided{q: F.W4,sticky: Bool,rem: Nat,
    value: {Nat.add(Nat.mul(W.rank(q,wb),den),rem) == target : Nat},fit: N.lt(rem,den),loss: {sticky == Nat.is_lt(0n,rem) : Bool},
    actual: {source == F.under(s,e,q,sticky) : F.F64},rounded: Rounding<wb,s,e,q,sticky>}

def from_division(+wb: Nat,+s: U32,+e: U32,+target: Nat,+den: Nat,+source: F.F64,+q: F.W4,+sticky: Bool,
    +word: {L.pow2(32n) == wb : Nat},entry: {source == F.under(s,e,q,sticky) : F.F64},
    division: A.Quotient<wb,65n,target,den,q,sticky>) -> Divided<wb,s,e,target,den,source>:
  A.Quotient{lo,hi,r,balance,fit,loss} = division
  Divided{q,sticky,r,balance,fit,loss,entry,route(U32.is_lt(e,4097),wb,s,e,q,sticky,word,word_top(wb,q,word,lo,hi),{==})}

def at_output(+wb: Nat,+s: U32,+e: U32,+f: Nat,+n: Nat,+d: Nat,+source: F.F64,out: F.W4 & Bool,
    word: {L.pow2(32n) == wb : Nat},entry: {source == F.Rd.div.q(s,e,out) : F.F64},
    cert: A.Division(wb,f,65n,n,d,out)) -> Divided<wb,s,e,Nat.mul(L.pow2(f),n),Nat.mul(d,L.pow2(f)),source>:
  (q,sticky) = out
  from_division(wb,s,e,Nat.mul(L.pow2(f),n),Nat.mul(d,L.pow2(f)),source,q,sticky,word,entry,cert)

def division(+base: Nat,+wb: Nat,+s: U32,+e: U32,+u: List<&2,U32>,+v: List<&2,U32>,word: {L.pow2(32n) == wb : Nat},
    cert: A.Division(wb,68n,65n,Big.value(base,u),Big.value(base,v),F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0}))) ->
    Divided<wb,s,e,Nat.mul(L.pow2(68n),Big.value(base,u)),Nat.mul(Big.value(base,v),L.pow2(68n)),
      F.Rd.div.q(s,e,F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0}))>:
  at_output(wb,s,e,68n,Big.value(base,u),Big.value(base,v),F.Rd.div.q(s,e,F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0})),
    F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0}),word,{==},cert)

