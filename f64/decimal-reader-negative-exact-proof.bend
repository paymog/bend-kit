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

def select_pair(flag: Bool,+d: List<&2,U32>,+den: List<&2,U32>,+bd: U32,+bs: U32) -> F.W4 & Bool:
  match flag:
    case True{}: F.Div.go(68n,F.Big.shl(den,67),F.Big.shl(d,Align.offset(True{},bd,bs)),F.W4{0,0,0,0})
    case False{}: F.Div.go(68n,F.Big.shl(F.Big.shl(den,Align.offset(False{},bd,bs)),67),d,F.W4{0,0,0,0})

def with_flag(+t: Bool,+case_at: Bool,+s: U32,+x: U32,+d: List<&2,U32>,+den: List<&2,U32>,+bd: U32,+bs: U32,+goal: F.F64,
    guard: {t == case_at : Bool},proof: {F.Rd.div.q(s,x,select_pair(case_at,d,den,bd,bs)) == goal : F.F64}) ->
    {F.Rd.div.q(s,x,select_pair(t,d,den,bd,bs)) == goal : F.F64}:
  %Equal.sym(Bool,t,case_at,guard) : {F.Rd.div.q(s,x,select_pair(_,d,den,bd,bs)) == goal : F.F64}
  proof

def exact(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+m: U32,+bd: U32,+bs: U32,+d: List<&2,U32>,+den: List<&2,U32>,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    window: Window.ReaderWindow<radix,base,d,den,bd,bs>,
    num: {U32.is_ge(U32.add(bs,66),bd) == True{} : Bool} -> Targets(radix,base,lim,s,exponent(bd,bs,m),F.Big.shl(d,Align.offset(True{},bd,bs)),den,goal),
    div: {U32.is_ge(U32.add(bs,66),bd) == False{} : Bool} -> Targets(radix,base,lim,s,exponent(bd,bs,m),d,F.Big.shl(den,Align.offset(False{},bd,bs)),goal)) ->
    {F.Rd.div.q(s,exponent(bd,bs,m),select_pair(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs)) == goal : F.F64}:
  match window:
    case Window.Numerator{+guard,proof}:
      +x = exponent(bd,bs,m)
      +u = F.Big.shl(d,Align.offset(True{},bd,bs))
      with_flag(U32.is_ge(U32.add(bs,66),bd),True{},s,x,d,den,bd,bs,goal,guard,
        Div.exact(radix,base,half,lim,s,x,u,den,goal,constants,word,half_pos,proof,num(guard)))
    case Window.Denominator{+guard,proof}:
      +x = exponent(bd,bs,m)
      +v = F.Big.shl(den,Align.offset(False{},bd,bs))
      with_flag(U32.is_ge(U32.add(bs,66),bd),False{},s,x,d,den,bd,bs,goal,guard,
        Div.exact(radix,base,half,lim,s,x,d,v,goal,constants,word,half_pos,proof,div(guard)))
