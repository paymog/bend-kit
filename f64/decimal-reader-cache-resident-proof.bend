import Base
import ./decimal-reader-fast-interval-proof.bend as I
import ./decimal-retained-proof.bend as Round
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-print-interval-proof.bend as End
import bend-mathlib@0.8.0.0/nat.bend as N

def below(even: Bool,+a: Nat,+b: Nat,+f: Nat,fp: N.lt(0n,f),proof: {End.below(even,a,b) == True{} : Bool}) ->
    {End.below(even,Nat.mul(a,f),Nat.mul(b,f)) == True{} : Bool}:
  match even:
    case True{}: N.mul_le_mul_right(a,b,f,proof)
    case False{}: Round.scale_strict(a,b,f,fp,proof)

def scaled(+even: Bool,+c: Nat,+lo: Nat,+hi: Nat,+p: Nat,+f: Nat,+fp: N.lt(0n,f),proof: I.Resident(even,c,lo,hi,p)) ->
    I.Resident(even,Nat.mul(c,f),Nat.mul(lo,f),Nat.mul(hi,f),Nat.mul(p,f)):
  (l,r) = proof
  ((%N.add_mul(p,lo,f) :
      {End.below(even,Nat.mul(c,f),_) == True{} : Bool}; below(even,c,Nat.add(p,lo),f,fp,l)),
   (%N.add_mul(c,hi,f) :
      {End.below(even,Nat.mul(p,f),_) == True{} : Bool}; below(even,p,Nat.add(c,hi),f,fp,r)))

def point(+C: Nat,+S: Nat,+f: Nat) -> {Nat.mul(Nat.mul(C,S),f) == Nat.mul(C,Nat.mul(S,f)) : Nat}:
  N.mul_assoc(C,S,f)

def exact(+even: Bool,+r: Nat,+S: Nat,+mm: Nat,+mp: Nat,+C: Nat,+D: Nat,+f: Nat,
    fp: N.lt(0n,f),proof: Mid.rational(even,r,S,mm,mp,C,D)) ->
    I.Resident(even,Nat.mul(r,Nat.mul(D,f)),Nat.mul(mm,Nat.mul(D,f)),Nat.mul(mp,Nat.mul(D,f)),Nat.mul(C,Nat.mul(S,f))):
  %N.mul_assoc(r,D,f) : I.Resident(even,_,Nat.mul(mm,Nat.mul(D,f)),Nat.mul(mp,Nat.mul(D,f)),Nat.mul(C,Nat.mul(S,f)))
  %N.mul_assoc(mm,D,f) : I.Resident(even,Nat.mul(Nat.mul(r,D),f),_,Nat.mul(mp,Nat.mul(D,f)),Nat.mul(C,Nat.mul(S,f)))
  %N.mul_assoc(mp,D,f) : I.Resident(even,Nat.mul(Nat.mul(r,D),f),Nat.mul(Nat.mul(mm,D),f),_,Nat.mul(C,Nat.mul(S,f)))
  %point(C,S,f) : I.Resident(even,Nat.mul(Nat.mul(r,D),f),Nat.mul(Nat.mul(mm,D),f),Nat.mul(Nat.mul(mp,D),f),_)
  scaled(even,Nat.mul(r,D),Nat.mul(mm,D),Nat.mul(mp,D),Nat.mul(C,S),f,fp,proof)

def center(+r: Nat,+g: Nat,+mp: Nat,+d: Nat,eq: {r == Nat.mul(g,mp) : Nat}) ->
    {Nat.mul(r,d) == Nat.mul(g,Nat.mul(mp,d)) : Nat}:
  Equal.trans(Nat,Nat.mul(r,d),Nat.mul(Nat.mul(g,mp),d),Nat.mul(g,Nat.mul(mp,d)),
    Equal.cong(Nat,Nat,t => Nat.mul(t,d),r,Nat.mul(g,mp),eq),N.mul_assoc(g,mp,d))
