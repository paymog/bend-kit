import Base
import ./round-even-proof.bend as Even
import ./round-remainder-proof.bend as Rem
import bend-mathlib@0.8.0.0/nat.bend as N

def midpoint_residue(r: Nat,+p: Nat,+odd: Bool) ->
    {Even.nearest(EQ{},False{},odd,Nat.is_lt(0n,r)) == Even.nearest(Nat.cmp(Nat.add(p,r),p),False{},odd,False{}) : Bool}:
  match r:
    case 0n:
      %N.add_zero_sym(p) : {odd == Even.nearest(Nat.cmp(_,p),False{},odd,False{}) : Bool}
      %Equal.sym(Cmp,Nat.cmp(p,p),EQ{},Rem.reflex(p)) : {odd == Even.nearest(_,False{},odd,False{}) : Bool}
      {==}
    case 1n+ +k:
      +n = Nat.add(p,1n+k)
      +above : N.lt(p,n) = (%N.add_zero(p) : N.lt(_,n); N.add_lt_add_left(0n,1n+k,p,{==}))
      %Equal.sym(Cmp,Nat.cmp(n,p),GT{},Rem.gt_rev(p,n,above)) : {True{} == Even.nearest(_,False{},odd,False{}) : Bool}
      {==}

def midpoint(t: Nat,+d: Nat,+r: Nat,+half: Nat,+odd: Bool,+sticky: Bool,
    flag: {sticky == Nat.is_lt(0n,r) : Bool},cmp: {Nat.cmp(t,half) == EQ{} : Cmp}) ->
    {Even.nearest(EQ{},False{},odd,sticky) == Even.nearest(Nat.cmp(Nat.add(Nat.mul(t,d),r),Nat.mul(half,d)),False{},odd,False{}) : Bool}:
  +eq = Rem.eq_cmp(t,half,cmp)
  +p = Nat.mul(half,d)
  %Equal.sym(Nat,t,half,eq) : {Even.nearest(EQ{},False{},odd,sticky) == Even.nearest(Nat.cmp(Nat.add(Nat.mul(_,d),r),p),False{},odd,False{}) : Bool}
  %Equal.sym(Bool,sticky,Nat.is_lt(0n,r),flag) : {Even.nearest(EQ{},False{},odd,_) == Even.nearest(Nat.cmp(Nat.add(p,r),p),False{},odd,False{}) : Bool}
  midpoint_residue(r,p,odd)

def exact_at(c: Cmp,+lo: Nat,+half: Nat,+d: Nat,+r: Nat,+odd: Bool,+sticky: Bool,
    pos: N.lt(0n,d),fit: N.lt(r,d),flag: {sticky == Nat.is_lt(0n,r) : Bool},test: {Nat.cmp(lo,half) == c : Cmp}) ->
    {Even.nearest(c,False{},odd,sticky) == Even.nearest(Nat.cmp(Nat.add(Nat.mul(lo,d),r),Nat.mul(half,d)),False{},odd,False{}) : Bool}:
  match c:
    case LT{}:
      +x = Nat.add(Nat.mul(lo,d),r)
      +y = Nat.mul(half,d)
      +before = Rem.rem_lt(d,lo,r,half,Equal.cong(Cmp,Bool,Cmp.is_lt,Nat.cmp(lo,half),LT{},test),fit)
      %Equal.sym(Cmp,Nat.cmp(x,y),LT{},Rem.lt_tag(Nat.cmp(x,y),before)) :
        {False{} == Even.nearest(_,False{},odd,False{}) : Bool}
      {==}
    case GT{}:
      +x = Nat.add(Nat.mul(lo,d),r)
      +y = Nat.mul(half,d)
      +after = Rem.rem_gt(d,lo,r,half,pos,Rem.reverse_lt(lo,half,test))
      %Equal.sym(Cmp,Nat.cmp(x,y),GT{},Rem.gt_rev(y,x,after)) :
        {True{} == Even.nearest(_,False{},odd,False{}) : Bool}
      {==}
    case EQ{}: midpoint(lo,d,r,half,odd,sticky,flag,test)

def exact(+lo: Nat,+half: Nat,+d: Nat,+r: Nat,+odd: Bool,+sticky: Bool,
    pos: N.lt(0n,d),fit: N.lt(r,d),flag: {sticky == Nat.is_lt(0n,r) : Bool}) ->
    {Even.nearest(Nat.cmp(lo,half),False{},odd,sticky) == Even.nearest(Nat.cmp(Nat.add(Nat.mul(lo,d),r),Nat.mul(half,d)),False{},odd,False{}) : Bool}:
  exact_at(Nat.cmp(lo,half),lo,half,d,r,odd,sticky,pos,fit,flag,{==})
