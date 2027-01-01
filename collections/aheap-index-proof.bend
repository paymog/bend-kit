import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

type Side<-j: Nat, -i: Nat> is Data:
  Left{eq: {j == Nat.double(i) : Nat}}
  Right{eq: {j == 1n+Nat.double(i) : Nat}}

def twice(+n: Nat) -> {Nat.mul(n, 2n) == Nat.double(n) : Nat}:
  Equal.trans(Nat, Nat.mul(n,2n), Nat.add(n,n), Nat.double(n), N.mul_two(n), N.double_eq_add_sym(n))

def left(+i: Nat) -> {Nat.div(Nat.double(i), 2n) == i : Nat}:
  Equal.sym(Nat, i, Nat.div(Nat.double(i),2n), L.div_unique(2n,i,0n,Nat.double(i),{==},{==},
    Equal.trans(Nat, Nat.add(Nat.mul(i,2n),0n), Nat.mul(i,2n), Nat.double(i), N.add_zero(Nat.mul(i,2n)), twice(i))))

def right(+i: Nat) -> {Nat.div(1n+Nat.double(i), 2n) == i : Nat}:
  Equal.sym(Nat, i, Nat.div(1n+Nat.double(i),2n), L.div_unique(2n,i,1n,1n+Nat.double(i),{==},{==},
    Equal.trans(Nat, Nat.add(Nat.mul(i,2n),1n), 1n+Nat.mul(i,2n), 1n+Nat.double(i), N.add_comm(Nat.mul(i,2n),1n), Equal.cong(Nat,Nat,k=>1n+k,Nat.mul(i,2n),Nat.double(i),twice(i)))))

def rem(r: Nat, +j: Nat, +i: Nat, h: N.lt(r,2n), e: {Nat.add(r,Nat.double(i)) == j : Nat}) -> Side<j,i>:
  match r:
    case 0n:
      Left{Equal.sym(Nat,Nat.double(i),j,e)}
    case 1n:
      Right{Equal.sym(Nat,1n+Nat.double(i),j,e)}
    case 2n+k:
      Empty.absurd(Side<j,i>,N.lt_zero(k)(h))

def side(+j: Nat) -> Side<j,Nat.div(j,2n)>:
  +r = Nat.mod(j,2n)
  +i = Nat.div(j,2n)
  rem(r,j,i,N.mod_lt(j,1n),
    (%twice(i) : {Nat.add(r,_) == j : Nat}
     %N.add_comm(Nat.mul(i,2n),r) : {_ == j : Nat}
     %N.mul_comm(2n,i) : {Nat.add(_,r) == j : Nat}
     N.div_add_mod(j,2n)))

def lower(+j: Nat, +i: Nat, e: Side<j,i>) -> N.le(Nat.double(i),j):
  match e:
    case Left{eq}:
      %Equal.sym(Nat,j,Nat.double(i),eq) : N.le(Nat.double(i),_)
      N.le_refl(Nat.double(i))
    case Right{eq}:
      %Equal.sym(Nat,j,1n+Nat.double(i),eq) : N.le(Nat.double(i),_)
      N.le_succ(Nat.double(i))

def smaller(+i: Nat, h: N.lt(0n,i)) -> N.lt(i,Nat.double(i)):
  match i:
    case 0n:
      h
    case 1n+ +p:
      %Equal.sym(Nat,Nat.double(1n+p),Nat.add(1n+p,1n+p),N.double_eq_add(1n+p)) : N.lt(1n+p,_)
      N.lt_add_of_pos_right(1n+p,p)

def parent_pos(+j: Nat, h: N.le(2n,j)) -> N.lt(0n,Nat.div(j,2n)):
  N.lt_of_succ_le(0n,Nat.div(j,2n),(%Equal.sym(Bool,Nat.is_le(1n,Nat.div(j,2n)),Nat.is_le(Nat.mul(1n,2n),j),N.le_div_iff_mul_le(1n,j,1n)) : {_ == True{} : Bool}; h))

def parent_lt(+j: Nat, h: N.le(2n,j)) -> N.lt(Nat.div(j,2n),j):
  +i = Nat.div(j,2n)
  N.lt_of_lt_of_le(i,Nat.double(i),j,smaller(i,parent_pos(j,h)),lower(j,i,side(j)))
