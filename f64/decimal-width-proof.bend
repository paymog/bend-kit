import Base
import ./decimal-limb-proof.bend as Big
import ./decimal-generator-proof.bend as Gen
import ./decimal-print-scale-proof.bend as S
import ./decimal-retained-proof.bend as Rank
import ./decimal-large-shift-proof.bend as Large
import bend-mathlib@0.8.0.0/nat.bend as N

def plus_one(+x: Nat) -> {Nat.add(x,1n) == 1n+x : Nat}:
  Equal.trans(Nat,Nat.add(x,1n),1n+Nat.add(x,0n),1n+x,N.add_succ(x,0n),
    Equal.cong(Nat,Nat,u => 1n+u,Nat.add(x,0n),x,N.add_zero(x)))

def twice_room(+m: Nat,+q: Nat,bound: N.lt(m,q)) -> N.lt(Nat.add(Nat.double(m),1n),Nat.double(q)):
  +d = Nat.double(m)
  %Equal.sym(Nat,Nat.add(d,1n),1n+d,plus_one(d)) : N.lt(_,Nat.double(q))
  N.lt_of_lt_of_le(1n+d,2n+d,Nat.double(q),N.lt_succ_self(1n+d),N.double_le_double(1n+m,q,N.succ_le_of_lt(m,q,bound)))

def numerator(+r: Nat,+m: Nat,+mp: Nat,eq: {r == Nat.mul(Nat.double(m),mp) : Nat}) ->
    {Nat.add(r,mp) == Nat.mul(Nat.add(Nat.double(m),1n),mp) : Nat}:
  +d = Nat.double(m)
  %Equal.sym(Nat,r,Nat.mul(d,mp),eq) : {Nat.add(_,mp) == Nat.mul(Nat.add(d,1n),mp) : Nat}
  %N.one_mul(mp) : {Nat.add(Nat.mul(d,mp),_) == Nat.mul(Nat.add(d,1n),mp) : Nat}
  Equal.sym(Nat,Nat.mul(Nat.add(d,1n),mp),Nat.add(Nat.mul(d,mp),Nat.mul(1n,mp)),N.add_mul(d,1n,mp))

def redistribute(+q: Nat,+mp: Nat) -> {Nat.mul(Nat.double(q),mp) == Nat.mul(Nat.add(mp,mp),q) : Nat}:
  +p = Nat.mul(q,mp)
  +r = Nat.mul(mp,q)
  %N.double_eq_add_sym(q) : {Nat.mul(_,mp) == Nat.mul(Nat.add(mp,mp),q) : Nat}
  Equal.trans(Nat,Nat.mul(Nat.add(q,q),mp),Nat.add(p,p),Nat.mul(Nat.add(mp,mp),q),N.add_mul(q,q,mp),
    Equal.trans(Nat,Nat.add(p,p),Nat.add(r,r),Nat.mul(Nat.add(mp,mp),q),Equal.cong(Nat,Nat,x => Nat.add(x,x),p,r,N.mul_comm(q,mp)),
      Equal.sym(Nat,Nat.mul(Nat.add(mp,mp),q),Nat.add(r,r),N.add_mul(mp,mp,q))))

def ordinary(+r: Nat,+mm: Nat,+mp: Nat,+m: Nat,+q: Nat,positive: N.lt(0n,mp),bound: N.lt(m,q),
    rank: {r == Nat.mul(Nat.double(m),mp) : Nat},same: {mm == mp : Nat}) -> N.lt(Nat.add(r,mp),Nat.mul(Nat.add(mm,mp),q)):
  +low = Nat.mul(Nat.add(Nat.double(m),1n),mp)
  %Equal.sym(Nat,Nat.add(r,mp),low,numerator(r,m,mp,rank)) : N.lt(_,Nat.mul(Nat.add(mm,mp),q))
  %Equal.sym(Nat,mm,mp,same) : N.lt(low,Nat.mul(Nat.add(_,mp),q))
  %redistribute(q,mp) : N.lt(low,_)
  Rank.scale_strict(Nat.add(Nat.double(m),1n),Nat.double(q),mp,positive,twice_room(m,q,bound))

def gap(+p: Nat,+q: Nat,h: N.lt(0n,q)) -> N.lt(p,Nat.add(q,p)):
  %N.zero_add(p) : N.lt(_,Nat.add(q,p))
  N.add_lt_add_right(0n,q,p,h)

def asymmetric(+r: Nat,+mm: Nat,+mp: Nat,+m: Nat,+q: Nat,low_pos: N.lt(0n,mm),factor_pos: N.lt(0n,q),
    bound: N.lt(Nat.double(m),q),rank: {r == Nat.mul(Nat.double(m),mp) : Nat}) -> N.lt(Nat.add(r,mp),Nat.mul(Nat.add(mm,mp),q)):
  +d = Nat.double(m)
  +lo = Nat.mul(Nat.add(d,1n),mp)
  +mid = Nat.mul(mp,q)
  +add = Nat.mul(mm,q)
  +le : N.le(Nat.add(d,1n),q) = (%Equal.sym(Nat,Nat.add(d,1n),1n+d,plus_one(d)) : N.le(_,q); N.succ_le_of_lt(d,q,bound))
  +reach : N.le(lo,mid) = (%N.mul_comm(q,mp) : N.le(lo,_); N.mul_le_mul_right(Nat.add(d,1n),q,mp,le))
  %Equal.sym(Nat,Nat.add(r,mp),lo,numerator(r,m,mp,rank)) : N.lt(_,Nat.mul(Nat.add(mm,mp),q))
  %Equal.sym(Nat,Nat.mul(Nat.add(mm,mp),q),Nat.add(add,mid),N.add_mul(mm,mp,q)) : N.lt(lo,_)
  N.lt_of_le_of_lt(lo,mid,Nat.add(add,mid),reach,gap(mid,add,Large.product_positive(mm,q,low_pos,factor_pos)))

def fuel(+f: Nat,+r: Nat,+s: Nat,+mm: Nat,+mp: Nat,+q: Nat,power: {Nat.pow(10n,f) == q : Nat},
    normalized: N.le(s,Nat.mul(Nat.add(r,mp),10n)),slack: N.lt(Nat.add(r,mp),Nat.mul(Nat.add(mm,mp),q))) -> Gen.Wide(f,S.Ratio{r,s,mp,mm}):
  +a = Nat.add(r,mp)
  +m = Nat.add(mm,mp)
  +cap = Nat.mul(m,q)
  +step = Rank.scale_strict(a,cap,10n,{==},slack)
  %Equal.sym(Nat,Nat.pow(10n,f),q,power) : N.lt(s,Nat.mul(m,Nat.mul(10n,_)))
  %N.mul_assoc(m,10n,q) : N.lt(s,_)
  %Big.product_order(m,q,10n) : N.lt(s,_)
  N.lt_of_le_of_lt(s,Nat.mul(a,10n),Nat.mul(cap,10n),normalized,step)
