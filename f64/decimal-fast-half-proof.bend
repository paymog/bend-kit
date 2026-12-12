import Base
import ./f64.bend as F
import ./decimal-fast-div10-proof.bend as D
import ./decimal-fast-symmetric-proof.bend as Sym
import ./decimal-cache-product-interval-proof.bend as Cell
import ./decimal-fast-floor-proof.bend as Floor
import ./decimal-fast-center-proof.bend as Center
import bend-mathlib@0.8.0.0/nat.bend as N

def residue(+den: Nat,+q: Nat,+num: Nat,+low: N.le(Nat.mul(q,den),num),hi: N.lt(num,Nat.mul(1n+q,den))) ->
    {Nat.add(Nat.mul(q,den),Nat.sub(num,Nat.mul(q,den))) == num : Nat} & N.lt(Nat.sub(num,Nat.mul(q,den)),den):
  +m = Nat.mul(q,den)
  +r = Nat.sub(num,m)
  +rank = Equal.trans(Nat,Nat.add(m,r),Nat.add(r,m),num,N.add_comm(m,r),N.sub_add_cancel(num,m,low))
  +top = Nat.add(den,m)
  +hi0 = Floor.lt_right_at(num,Nat.mul(1n+q,den),top,{==},hi)
  (rank,N.lt_of_add_lt_add_right(r,den,m,D.lt_at(Nat.add(r,m),num,top,N.sub_add_cancel(num,m,low),hi0)))

def exact_tail(exact: Bool,+n: Nat,+q: Nat,r: Nat,split: {Nat.add(q,r) == n : Nat},flag: Cell.Endpoint(exact,q,n)) ->
    {Bool.not(exact) == Nat.is_lt(0n,r) : Bool}:
  match exact r:
    case True{} 0n: {==}
    case False{} 1n+k: {==}
    case False{} 0n:
      +rank = Equal.trans(Nat,q,Nat.add(q,0n),n,N.add_zero_sym(q),split)
      Empty.absurd({True{} == False{} : Bool},N.lt_irrefl(q)(Floor.lt_right_at(q,n,q,Equal.sym(Nat,q,n,rank),flag)))
    case True{} 1n+ +k:
      +u = Nat.add(q,1n+k)
      +lt = D.lt_at(q,Nat.add(q,0n),u,N.add_zero_sym(q),N.add_lt_add_left(0n,1n+k,q,{==}))
      +eq = Equal.trans(Nat,u,n,q,split,Equal.sym(Nat,q,n,flag))
      Empty.absurd({False{} == True{} : Bool},N.lt_irrefl(q)(Floor.lt_right_at(q,u,q,eq,lt)))

def even_tail(odd: Bool,+d: Nat,+r: Nat,tail: {False{} == Nat.is_lt(0n,r) : Bool}) -> Sym.Side(odd,Nat.add(d,r),d):
  +z = N.le_of_not_lt(0n,r,Equal.sym(Bool,False{},Nat.is_lt(0n,r),tail))
  +eq = N.le_antisymm(r,0n,z,N.zero_le(r))
  +sum = Equal.trans(Nat,Nat.add(d,r),Nat.add(d,0n),d,Equal.cong(Nat,Nat,j => Nat.add(d,j),r,0n,eq),N.add_zero(d))
  Center.equal_side(odd,Nat.add(d,r),d,sum)

def first_round(half: Bool,exact: Bool,+d: Nat,+r: Nat,+odd: Bool,
    fit: N.lt(r,d),tail: {Bool.not(exact) == Nat.is_lt(0n,r) : Bool}) ->
    Sym.Side(Bool.and(half,Bool.or(Bool.not(exact),odd)),Nat.add(Bool.pick(Nat,half,d,0n),r),d):
  match half exact:
    case False{} _: N.le_of_lt(r,d,fit)
    case True{} False{}: N.le_add_right(d,r)
    case True{} True{}: even_tail(odd,d,r,tail)

def sticky(out: F.W4 & Bool) -> Bool:
  (_,lost) = out
  lost

def flag_one(w: F.W4) -> {sticky(F.W4.shr(w,1)) == F.Fast.odd(F.Fast.low(w)) : Bool}:
  match w:
    case F.W4{_,_,_,_}: {==}
