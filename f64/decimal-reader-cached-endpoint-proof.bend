import Base
import ./f64.bend as F
import ./decimal-reader-fast-interval-proof.bend as I
import ./decimal-reader-fraction-proof.bend as Raw
import ./decimal-render-midpoint-proof.bend as Mid
import ./decimal-neighbors-proof.bend as Near
import ./decimal-quotient-word-proof.bend as W
import ./decimal-limb-proof.bend as Big
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def numerator(+rank: Nat,+exp: Nat,+d: Nat) -> Nat: Nat.mul(Nat.mul(rank,L.pow2(exp)),d)
def denominator(+d: Nat,+bias: Nat) -> Nat: Nat.mul(d,L.pow2(bias))
def step(+d: Nat,+s: Nat,+exp: Nat) -> Nat: Nat.mul(d,Nat.mul(s,L.pow2(exp)))

def point(+rank: Nat,+d: Nat,+s: Nat,+exp: Nat) ->
    {Nat.mul(numerator(rank,exp,d),s) == Nat.mul(rank,step(d,s,exp)) : Nat}:
  +p = L.pow2(exp)
  +a = Nat.mul(rank,p)
  +u = Nat.mul(d,s)
  +left = Nat.mul(Nat.mul(a,d),s)
  +mid = Nat.mul(Nat.mul(rank,p),u)
  +next = Nat.mul(rank,Nat.mul(p,u))
  +goal = Nat.mul(rank,Nat.mul(d,Nat.mul(s,p)))
  Equal.trans(Nat,left,mid,goal,N.mul_assoc(a,d,s),
    Equal.trans(Nat,mid,next,goal,N.mul_assoc(rank,p,u),
      Equal.cong(Nat,Nat,t => Nat.mul(rank,t),Nat.mul(p,u),Nat.mul(d,Nat.mul(s,p)),
        Equal.trans(Nat,Nat.mul(p,u),Nat.mul(u,p),Nat.mul(d,Nat.mul(s,p)),N.mul_comm(p,u),N.mul_assoc(d,s,p)))))

def raw(+base: Nat,+e: U32,+w: F.W4,+d: Nat,+bias: Nat) ->
    Raw.Exact<base,e,w,False{},numerator(W.rank(w,base),U32.to_nat(e),d),denominator(d,bias),bias>:
  +n = W.rank(w,base)
  +a = Nat.mul(n,L.pow2(U32.to_nat(e)))
  +b = L.pow2(bias)
  +num = Nat.mul(a,d)
  +zero = Nat.mul(n,1n)
  +balance = Equal.trans(Nat,Nat.add(zero,0n),zero,n,N.add_zero(zero),N.mul_one(n))
  +ratio = Equal.trans(Nat,Nat.mul(a,Nat.mul(d,b)),Nat.mul(num,b),Nat.mul(num,Nat.mul(1n,b)),
    Equal.sym(Nat,Nat.mul(num,b),Nat.mul(a,Nat.mul(d,b)),N.mul_assoc(a,d,b)),
    Equal.cong(Nat,Nat,t => Nat.mul(num,t),b,Nat.mul(1n,b),Equal.sym(Nat,Nat.mul(1n,b),b,N.one_mul(b))))
  Raw.Exact{n,1n,0n,balance,{==},{==},ratio,Raw.Integral{{==}}}

def resident(+even: Bool,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+rank: Nat,+d: Nat,+bias: Nat,+exp: Nat,
    proof: I.Resident(even,Nat.mul(r,denominator(d,bias)),Nat.mul(mm,denominator(d,bias)),Nat.mul(mp,denominator(d,bias)),Nat.mul(rank,step(d,s,exp)))) ->
    Mid.rational(even,r,s,mm,mp,numerator(rank,exp,d),denominator(d,bias)):
  +den = denominator(d,bias)
  +num = numerator(rank,exp,d)
  +old = Nat.mul(rank,step(d,s,exp))
  +new = Nat.mul(num,s)
  %Equal.sym(Nat,new,old,point(rank,d,s,exp)) : I.Resident(even,Nat.mul(r,den),Nat.mul(mm,den),Nat.mul(mp,den),_)
  proof

def replay(+base: Nat,+sign: U32,+e: U32,+w: F.W4,+d: Nat,+bias: Nat,+goal: F.F64,
    round: Raw.Replay(base,sign,numerator(W.rank(w,base),U32.to_nat(e),d),denominator(d,bias),bias,goal)) -> {F.under(sign,e,w,False{}) == goal : F.F64}:
  round(e,w,False{},raw(base,e,w,d,bias))
