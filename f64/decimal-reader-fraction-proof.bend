import Base
import ./f64.bend as F
import ./decimal-quotient-word-proof.bend as W
import ./decimal-under-proof.bend as Under
import ./decimal-reader-under-ratio-proof.bend as Floor
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


type Ready<-e: U32,-rank: Nat,-r: Nat> is Data:
  MinExp{at: {U32.is_lt(4097,e) == False{} : Bool}}
  Integral{zero: {r == 0n : Nat}}
  Wide{width: N.le(L.pow2(53n),rank)}

type Exact<-base: Nat,-e: U32,-w: F.W4,-sticky: Bool,-C: Nat,-D: Nat,-bias: Nat> is Type:
  Exact{n: Nat,d: Nat,r: Nat,
    balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat},
    ready: Ready<e,W.rank(w,base),r>}

def wide(+base: Nat,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,+n: Nat,+d: Nat,+r: Nat,
    width: N.le(L.pow2(53n),W.rank(w,base)),balance: {Nat.add(Nat.mul(W.rank(w,base),d),r) == n : Nat},
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(e))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) -> Exact<base,e,w,sticky,C,D,bias>:
  Exact{n,d,r,balance,fit,loss,ratio,Wide{width}}

def Replay(+base: Nat,+s: U32,+C: Nat,+D: Nat,+bias: Nat,+goal: F.F64) -> Type:
  @+e: U32 -> @+w: F.W4 -> @+sticky: Bool -> Exact<base,e,w,sticky,C,D,bias> -> {F.under(s,e,w,sticky) == goal : F.F64}

def Norm(+base: Nat,+s: U32,+C: Nat,+D: Nat,+bias: Nat,+goal: F.F64) -> Type:
  @+e: U32 -> @+w: F.W4 -> @+sticky: Bool -> {U32.is_lt(e,4097) == False{} : Bool} ->
  Exact<base,e,w,sticky,C,D,bias> -> {F.norm.go(F.Norm{s,e,w,sticky}) == goal : F.F64}

def min_fraction(+base: Nat,+e: U32,+q: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,+n: Nat,+d: Nat,+r: Nat,+at: Nat,
    index: {U32.to_nat(e) == at : Nat},clipped: {U32.is_lt(4097,e) == False{} : Bool},
    balance: {Nat.add(Nat.mul(W.rank(q,base),d),r) == n : Nat},
    fit: N.lt(r,d),loss: {sticky == Nat.is_lt(0n,r) : Bool},
    cross: {Nat.mul(Nat.mul(n,L.pow2(at)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) -> Exact<base,e,q,sticky,C,D,bias>:
  Exact{n,d,r,balance,fit,loss,(%Equal.sym(Nat,U32.to_nat(e),at,index) :
    {Nat.mul(Nat.mul(n,L.pow2(_)),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}; cross),MinExp{clipped}}

def after_floor(+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,+n: Nat,+d: Nat,+goal: F.F64,
    floor: Floor.Floor<base,s,e,w,sticky,n,d,C,D,bias>,round: Norm(base,s,C,D,bias,goal)) -> {F.under(s,e,w,sticky) == goal : F.F64}:
  Floor.Floor{+q,+lost,r,den,balance,fit,loss,dp,ratio,entry} = floor
  +flag = Bool.or(sticky,lost)
  +norm = F.norm.go(F.Norm{s,4097,q,flag})
  Equal.trans(F.F64,F.under(s,e,w,sticky),norm,goal,entry,
    round(4097,q,flag,{==},min_fraction(base,4097,q,flag,C,D,bias,n,den,r,4097n,{==},{==},balance,fit,loss,ratio)))

def route(low: Bool,+base: Nat,+s: U32,+e: U32,+w: F.W4,+sticky: Bool,+C: Nat,+D: Nat,+bias: Nat,+goal: F.F64,
    +guard: {U32.is_lt(e,4097) == low : Bool},word: {L.pow2(32n) == base : Nat},bp: N.lt(0n,base),
    input: Exact<base,e,w,sticky,C,D,bias>,round: Norm(base,s,C,D,bias,goal)) -> {F.under(s,e,w,sticky) == goal : F.F64}:
  match low input:
    case True{} Exact{+n,+d,+r,balance,+fit,loss,ratio,ready}:
      +dp = N.lt_of_le_of_lt(0n,r,d,N.zero_le(r),fit)
      after_floor(base,s,e,w,sticky,C,D,bias,n,d,goal,Floor.exact(base,s,e,w,sticky,n,d,r,C,D,bias,word,bp,guard,balance,dp,fit,loss,ratio),round)
    case False{} value:
      Equal.trans(F.F64,F.under(s,e,w,sticky),F.norm.go(F.Norm{s,e,w,sticky}),goal,Under.unshifted(s,e,w,sticky,guard),round(e,w,sticky,guard,value))
