import Base
import ./text.bend as T
import ./distance-model-proof.bend as D
import ../lemmas/lemmas.bend as L
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def Bounded(+base: Nat,xs: List<&2,U32>) -> Type:
  match xs:
    case Nil{}: Unit
    case Con{w,t}: N.le(U32.to_nat(w),base) & Bounded(1n+base,t)

def limit(-a: Nat,-cap: Nat,e: {cap == L.pow2(32n) : Nat},h: N.lt(a,cap)) -> N.lt(a,L.pow2(32n)):
  %e : N.lt(a,_)
  h

def left_bound(+u: Nat,+l: Nat,+d: Nat,+same: Bool,+base: Nat,hl: N.le(l,base)) -> N.le(D.cell(u,l,d,same),1n+base):
  +m = Nat.min(1n+u,1n+l)
  +k = D.cell(u,l,d,same)
  N.le_trans(k,m,1n+base,N.min_le_left(m,Nat.add(d,D.cost(same))),
    N.le_trans(m,1n+l,1n+base,N.min_le_right(1n+u,1n+l),N.succ_le_succ(l,base,hl)))

def cost_bound(same: Bool) -> N.le(D.cost(same),1n):
  match same:
    case True{}: {==}
    case False{}: {==}

def diag_bound(+d: Nat,+base: Nat,+same: Bool,h: N.le(d,base)) -> N.le(Nat.add(d,D.cost(same)),1n+base):
  %N.add_comm(base,1n) : N.le(Nat.add(d,D.cost(same)),_)
  N.add_le_add(d,D.cost(same),base,1n,h,cost_bound(same))

def step(+u: U32,+l: U32,+d: U32,+same: Bool,+base: Nat,+cap: Nat,+cap_eq: {cap == L.pow2(32n) : Nat},
  hu: N.le(U32.to_nat(u),1n+base),hl: N.le(U32.to_nat(l),1n+base),hd: N.le(U32.to_nat(d),base),+fit: N.lt(2n+base,cap)) ->
  {U32.to_nat(D.word_cell(u,l,d,same)) == D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same) : Nat}:
  +x = U32.to_nat(u)
  +y = U32.to_nat(l)
  +z = U32.to_nat(d)
  +q = Nat.add(z,D.cost(same))
  D.cell_bridge(u,l,d,same,
    limit(1n+x,cap,cap_eq,N.lt_of_le_of_lt(1n+x,2n+base,cap,N.succ_le_succ(x,1n+base,hu),fit)),
    limit(1n+y,cap,cap_eq,N.lt_of_le_of_lt(1n+y,2n+base,cap,N.succ_le_succ(y,1n+base,hl),fit)),
    limit(q,cap,cap_eq,N.lt_of_le_of_lt(q,2n+base,cap,
      N.le_trans(q,1n+base,2n+base,diag_bound(z,base,same,hd),N.le_of_lt(1n+base,2n+base,N.lt_succ_self(1n+base))),fit)))

def step_bound(+u: U32,+l: U32,+d: U32,+same: Bool,+base: Nat,hl: N.le(U32.to_nat(l),1n+base),
  e: {U32.to_nat(D.word_cell(u,l,d,same)) == D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same) : Nat}) ->
  N.le(U32.to_nat(D.word_cell(u,l,d,same)),2n+base):
  +w = U32.to_nat(D.word_cell(u,l,d,same))
  +k = D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same)
  %Equal.sym(Nat,w,k,e) : N.le(_,2n+base)
  left_bound(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same,1n+base,hl)

def after_col(+base: Nat,+p: Nat,+cap: Nat,h: N.lt(Nat.add(1n+base,1n+p),cap)) -> N.lt(Nat.add(2n+base,p),cap):
  L.lt_rw(Nat.add(2n+base,p),Nat.add(1n+base,1n+p),cap,P.add_succ(1n+base,p),h)

def Row(~A: Data,~eq: A -> A -> Bool,+b: List<&2,A>,+up: List<&2,U32>,+x: A,+d: U32,+l: U32,+base: Nat) -> Type:
  {D.observe(T.lev.row(~A,~eq,b,up,x,d,l)) == D.row(~A,~eq,b,D.observe(up),x,U32.to_nat(d),U32.to_nat(l)) : List<&2,Nat>} &
  Bounded(2n+base,T.lev.row(~A,~eq,b,up,x,d,l))

def merge_row(~A: Data,~eq: A -> A -> Bool,+b: List<&2,A>,+up: List<&2,U32>,+x: A,+u: U32,+l: U32,+d: U32,+same: Bool,+base: Nat,
  e: {U32.to_nat(D.word_cell(u,l,d,same)) == D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same) : Nat},
  h: N.le(U32.to_nat(D.word_cell(u,l,d,same)),2n+base),s: Row(~A,~eq,b,up,x,u,D.word_cell(u,l,d,same),1n+base)) ->
  {D.observe(D.word_cell(u,l,d,same) <> T.lev.row(~A,~eq,b,up,x,u,D.word_cell(u,l,d,same))) ==
    D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same) <> D.row(~A,~eq,b,D.observe(up),x,U32.to_nat(u),D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same)) : List<&2,Nat>} &
  Bounded(2n+base,D.word_cell(u,l,d,same) <> T.lev.row(~A,~eq,b,up,x,u,D.word_cell(u,l,d,same))):
  (rest,bounds) = s
  +w = D.word_cell(u,l,d,same)
  +c = D.cell(U32.to_nat(u),U32.to_nat(l),U32.to_nat(d),same)
  +eq_row : {D.observe(w <> T.lev.row(~A,~eq,b,up,x,u,w)) == c <> D.row(~A,~eq,b,D.observe(up),x,U32.to_nat(u),c) : List<&2,Nat>} =
    (%e : {D.observe(w <> T.lev.row(~A,~eq,b,up,x,u,w)) == _ <> D.row(~A,~eq,b,D.observe(up),x,U32.to_nat(u),_) : List<&2,Nat>}
     %rest : {U32.to_nat(w) <> D.observe(T.lev.row(~A,~eq,b,up,x,u,w)) == U32.to_nat(w) <> _ : List<&2,Nat>}
     {==})
  (eq_row,(h,bounds))

def row(~A: Data,~eq: A -> A -> Bool,+b: List<&2,A>,+up: List<&2,U32>,+x: A,+d: U32,+l: U32,+base: Nat,+cap: Nat,
  +cap_eq: {cap == L.pow2(32n) : Nat},bu: Bounded(1n+base,up),+bl: N.le(U32.to_nat(l),1n+base),bd: N.le(U32.to_nat(d),base),
  budget: N.lt(Nat.add(1n+base,List.length(&2,A,b)),cap)) -> Row(~A,~eq,b,up,x,d,l,base):
  match b up:
    case Con{+y,+bt} Con{+u,+ut}:
      (+hu,ht) = bu
      +size = List.length(&2,A,bt)
      +next = after_col(base,size,cap,budget)
      +fit = N.lt_of_le_of_lt(2n+base,Nat.add(2n+base,size),cap,N.le_add_right(2n+base,size),next)
      +same = eq(x,y)
      +w = D.word_cell(u,l,d,same)
      +e = step(u,l,d,same,base,cap,cap_eq,hu,bl,bd,fit)
      +h = step_bound(u,l,d,same,base,bl,e)
      merge_row(~A,~eq,bt,ut,x,u,l,d,same,base,e,h,row(~A,~eq,bt,ut,x,u,w,1n+base,cap,cap_eq,ht,h,hu,next))
    case Nil{} _: ({==},Unit{})
    case _ Nil{}: ({==},Unit{})

