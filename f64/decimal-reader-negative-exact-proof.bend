import Base
import ./f64.bend as F
import ./decimal-reader-division-exact-proof.bend as Div
import ./decimal-reader-normalized-proof.bend as Normal
import ./decimal-reader-align-proof.bend as Align
import ./decimal-reader-window-proof.bend as Window
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def with_num(+t: Bool,+d: List<&2,U32>,+den: List<&2,U32>,+bd: U32,+bs: U32,+goal: F.F64,-parse: List<&2,U32> -> List<&2,U32> -> F.F64,
    guard: {t == True{} : Bool},result: {parse(F.Big.shl(d,Align.offset(True{},bd,bs)),den) == goal : F.F64}) ->
    {F.Rd.neg.go(t,d,den,bd,bs,parse) == goal : F.F64}:
  %Equal.sym(Bool,t,True{},guard) : {F.Rd.neg.go(_,d,den,bd,bs,parse) == goal : F.F64}
  result

def with_den(+t: Bool,+d: List<&2,U32>,+den: List<&2,U32>,+bd: U32,+bs: U32,+goal: F.F64,-parse: List<&2,U32> -> List<&2,U32> -> F.F64,
    guard: {t == False{} : Bool},result: {parse(d,F.Big.shl(den,Align.offset(False{},bd,bs))) == goal : F.F64}) ->
    {F.Rd.neg.go(t,d,den,bd,bs,parse) == goal : F.F64}:
  %Equal.sym(Bool,t,False{},guard) : {F.Rd.neg.go(_,d,den,bd,bs,parse) == goal : F.F64}
  result

def exact(+radix: Nat,+base: Nat,+half: Nat,+lim: Nat,+s: U32,+x: U32,+bd: U32,+bs: U32,+d: List<&2,U32>,+den: List<&2,U32>,+goal: F.F64,
    constants: Normal.Constants<base,half,lim>,word: {L.pow2(32n) == base : Nat},half_pos: N.lt(0n,half),
    window: Window.ReaderWindow<radix,base,d,den,bd,bs>,
    num: {U32.is_ge(U32.add(bs,66),bd) == True{} : Bool} -> Div.Targets<base,lim,s,x,Nat.mul(L.pow2(68n),Big.value(radix,F.Big.shl(d,Align.offset(True{},bd,bs)))),Nat.mul(Big.value(radix,den),L.pow2(68n)),goal>,
    div: {U32.is_ge(U32.add(bs,66),bd) == False{} : Bool} -> Div.Targets<base,lim,s,x,Nat.mul(L.pow2(68n),Big.value(radix,d)),Nat.mul(Big.value(radix,F.Big.shl(den,Align.offset(False{},bd,bs))),L.pow2(68n)),goal>) ->
    {F.Rd.neg.go(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,u => v => F.Rd.div.q(s,x,F.Div.go(68n,F.Big.shl(v,67),u,F.W4{0,0,0,0}))) == goal : F.F64}:
  match window:
    case Window.Numerator{+guard,proof}:
      +u = F.Big.shl(d,Align.offset(True{},bd,bs))
      with_num(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,goal,a => b => F.Rd.div.q(s,x,F.Div.go(68n,F.Big.shl(b,67),a,F.W4{0,0,0,0})),guard,
        Div.exact(radix,base,half,lim,s,x,u,den,goal,constants,word,half_pos,proof,num(guard)))
    case Window.Denominator{+guard,proof}:
      +v = F.Big.shl(den,Align.offset(False{},bd,bs))
      with_den(U32.is_ge(U32.add(bs,66),bd),d,den,bd,bs,goal,a => b => F.Rd.div.q(s,x,F.Div.go(68n,F.Big.shl(b,67),a,F.W4{0,0,0,0})),guard,
        Div.exact(radix,base,half,lim,s,x,d,v,goal,constants,word,half_pos,proof,div(guard)))
