import Base
import ./f64.bend as F
import ./decimal-reader-division-exact-proof.bend as Div
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-window-proof.bend as Window
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exponent(+bd: U32,+bs: U32,+m: U32) -> U32:
  U32.sub(U32.sub(U32.add(5169,bd),m),bs)

def Targets(+radix: Nat,+base: Nat,+lim: Nat,+s: U32,+x: U32,+u: List<&2,U32>,+v: List<&2,U32>,+goal: F.F64) -> Type:
  Div.Targets<base,lim,s,x,Nat.mul(L.pow2(68n),Big.value(radix,u)),Nat.mul(Big.value(radix,v),L.pow2(68n)),goal>

def exact(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+m: U32,+bd: U32,+bs: U32,+d: List<&2,U32>,+den: List<&2,U32>,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    window: Window.ReaderWindow<radix,base,d,den,bd,bs>,
    num: {U32.is_ge(U32.add(bs,66),bd) == True{} : Bool} -> Targets(radix,base,lim,s,exponent(bd,bs,m),F.Big.shl(d,Align.offset(True{},bd,bs)),den,goal),
    div: {U32.is_ge(U32.add(bs,66),bd) == False{} : Bool} -> Targets(radix,base,lim,s,exponent(bd,bs,m),d,F.Big.shl(den,Align.offset(False{},bd,bs)),goal)) ->
    {F.Rd.neg.go(s,d,den,m,bd,bs) == goal : F.F64}:
  match window:
    case Window.Numerator{+guard,proof}:
      +x = exponent(bd,bs,m)
      +u = F.Big.shl(d,Align.offset(True{},bd,bs))
      %Equal.sym(Bool,U32.is_ge(U32.add(bs,66),bd),True{},guard) :
        {F.Txt.if(F.F64,_,i => F.Rd.div(s,x,u,den),i => F.Rd.div(s,x,d,F.Big.shl(den,Align.offset(False{},bd,bs)))) == goal : F.F64}
      Div.exact(radix,base,half,lim,s,x,u,den,goal,constants,word,half_pos,proof,num(guard))
    case Window.Denominator{+guard,proof}:
      +x = exponent(bd,bs,m)
      +v = F.Big.shl(den,Align.offset(False{},bd,bs))
      %Equal.sym(Bool,U32.is_ge(U32.add(bs,66),bd),False{},guard) :
        {F.Txt.if(F.F64,_,i => F.Rd.div(s,x,F.Big.shl(d,Align.offset(True{},bd,bs)),den),i => F.Rd.div(s,x,d,v)) == goal : F.F64}
      Div.exact(radix,base,half,lim,s,x,d,v,goal,constants,word,half_pos,proof,div(guard))
