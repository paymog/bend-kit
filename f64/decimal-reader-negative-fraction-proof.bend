import Base
import ./f64.bend as F
import ./decimal-alignment-proof.bend as Div
import ./decimal-reader-negative-exact-proof.bend as Neg
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-window-proof.bend as Window
import ./decimal-quotient-word-proof.bend as Word
import ./decimal-limb-proof.bend as Big
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def weaken(+rank: Nat,+a: Nat,+b: Nat,lt: N.lt(a,b),lo: N.le(L.pow2(b),rank)) -> N.le(L.pow2(a),rank):
  +p = L.pow2(a)
  +s = L.pow2(b)
  N.le_trans(p,s,rank,N.le_of_lt(p,s,Field.pow2_lt(a,b,lt)),lo)

def from_quotient(+base: Nat,+x: U32,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+q: F.W4,+sticky: Bool,+k: Nat,+bias: Nat,
    enough: N.lt(53n,k),proof: Div.Quotient<base,k,n,d,q,sticky>,
    ratio: {Nat.mul(Nat.mul(n,L.pow2(U32.to_nat(x))),D) == Nat.mul(C,Nat.mul(d,L.pow2(bias))) : Nat}) ->
    Raw.Exact<base,x,q,sticky,C,D,bias>:
  Div.Quotient{lo,hi,r,balance,fit,loss} = proof
  +rank = Word.rank(q,base)
  width : N.le(L.pow2(53n),rank) = weaken(rank,53n,k,enough,lo)
  Raw.wide(base,x,q,sticky,C,D,bias,n,d,r,width,balance,fit,loss,ratio)

def divided(+base: Nat,+s: U32,+x: U32,+n: Nat,+d: Nat,+C: Nat,+D: Nat,+goal: F.F64,+bias: Nat,+fuel: Nat,+k: Nat,out: F.W4 & Bool,
    enough: N.lt(53n,k),proof: Div.Division(base,fuel,k,n,d,out),
    ratio: {Nat.mul(Nat.mul(Nat.mul(L.pow2(fuel),n),L.pow2(U32.to_nat(x))),D) == Nat.mul(C,Nat.mul(Nat.mul(d,L.pow2(fuel)),L.pow2(bias))) : Nat},
    round: Raw.Replay(base,s,C,D,bias,goal)) -> {F.Rd.div.q(s,x,out) == goal : F.F64}:
  (+q,+sticky) = out
  round(x,q,sticky,from_quotient(base,x,Nat.mul(L.pow2(fuel),n),Nat.mul(d,L.pow2(fuel)),C,D,q,sticky,k,bias,enough,proof,ratio))

def parse(+s: U32,+x: U32,+fuel: Nat,+shift: U32,u: List<&2,U32>,v: List<&2,U32>) -> F.F64:
  F.Rd.div.q(s,x,F.Div.go(fuel,F.Big.shl(v,shift),u,F.W4{0,0,0,0}))

def aligned(+radix: Nat,+base: Nat,+s: U32,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,
    +C: Nat,+D: Nat,+goal: F.F64,+bias: Nat,+fuel: Nat,+shift: U32,+k: Nat,
    enough: N.lt(53n,k),proof: Div.Division(base,fuel,k,Big.value(radix,u),Big.value(radix,v),F.Div.go(fuel,F.Big.shl(v,shift),u,F.W4{0,0,0,0})),
    ratio: {Nat.mul(Nat.mul(Nat.mul(L.pow2(fuel),Big.value(radix,u)),L.pow2(U32.to_nat(x))),D)
      == Nat.mul(C,Nat.mul(Nat.mul(Big.value(radix,v),L.pow2(fuel)),L.pow2(bias))) : Nat},
    round: Raw.Replay(base,s,C,D,bias,goal)) -> {parse(s,x,fuel,shift,u,v) == goal : F.F64}:
  divided(base,s,x,Big.value(radix,u),Big.value(radix,v),C,D,goal,bias,fuel,k,F.Div.go(fuel,F.Big.shl(v,shift),u,F.W4{0,0,0,0}),enough,proof,ratio,round)

def ratio_at(+radix: Nat,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,+C: Nat,+D: Nat,+bias: Nat,+fuel: Nat) -> Type:
  {Nat.mul(Nat.mul(Nat.mul(L.pow2(fuel),Big.value(radix,u)),L.pow2(U32.to_nat(x))),D)
    == Nat.mul(C,Nat.mul(Nat.mul(Big.value(radix,v),L.pow2(fuel)),L.pow2(bias))) : Nat}

def RatioRunner(+radix: Nat,+base: Nat,+s: U32,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,
    +C: Nat,+D: Nat,+goal: F.F64,+bias: Nat,+fuel: Nat,+shift: U32,+k: Nat) -> Type:
  Div.Division(base,fuel,k,Big.value(radix,u),Big.value(radix,v),F.Div.go(fuel,F.Big.shl(v,shift),u,F.W4{0,0,0,0})) ->
  ratio_at(radix,x,u,v,C,D,bias,fuel) -> Raw.Replay(base,s,C,D,bias,goal) -> {parse(s,x,fuel,shift,u,v) == goal : F.F64}

def runner(+radix: Nat,+base: Nat,+s: U32,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,
    +C: Nat,+D: Nat,+goal: F.F64,+bias: Nat,+fuel: Nat,+shift: U32,+k: Nat,enough: N.lt(53n,k)) ->
    RatioRunner(radix,base,s,x,u,v,C,D,goal,bias,fuel,shift,k):
  proof => ratio => round => aligned(radix,base,s,x,u,v,C,D,goal,bias,fuel,shift,k,enough,proof,ratio,round)

def divided68(+radix: Nat,+base: Nat,+s: U32,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,+C: Nat,+D: Nat,+goal: F.F64,+bias: Nat) ->
    RatioRunner(radix,base,s,x,u,v,C,D,goal,bias,68n,67,65n):
  runner(radix,base,s,x,u,v,C,D,goal,bias,68n,67,65n,{==})

def replay(+radix: Nat,+base: Nat,+s: U32,+x: U32,+bd: U32,+bs: U32,+d: List<&2,U32>,+den: List<&2,U32>,+C: Nat,+D: Nat,+goal: F.F64,+bias: Nat,
    window: Window.ReaderWindow<radix,base,d,den,bd,bs>,
    num: {U32.is_ge(U32.add(bs,66),bd) == True{} : Bool} -> ratio_at(radix,x,F.Big.shl(d,Align.offset(True{},bd,bs)),den,C,D,bias,68n),
    div: {U32.is_ge(U32.add(bs,66),bd) == False{} : Bool} -> ratio_at(radix,x,d,F.Big.shl(den,Align.offset(False{},bd,bs)),C,D,bias,68n),
    round: Raw.Replay(base,s,C,D,bias,goal)) ->
    {F.Rd.neg.go(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,parse(s,x,68n,67)) == goal : F.F64}:
  match window:
    case Window.Numerator{+guard,proof}:
      +u = F.Big.shl(d,Align.offset(True{},bd,bs))
      Neg.with_num(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,goal,parse(s,x,68n,67),guard,
        divided68(radix,base,s,x,u,den,C,D,goal,bias,proof,num(guard),round))
    case Window.Denominator{+guard,proof}:
      +v = F.Big.shl(den,Align.offset(False{},bd,bs))
      Neg.with_den(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,goal,parse(s,x,68n,67),guard,
        divided68(radix,base,s,x,d,v,C,D,goal,bias,proof,div(guard),round))
