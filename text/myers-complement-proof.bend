import Base
import ../lemmas/perfect.bend as P
import ../collections/vec-list-model.bend as V
import bend-mathlib@0.8.0.0/nat.bend as N

type Counts<-n: Nat,-m: Nat,-d: Nat,-i: Nat> is Data:
  Residual{same: Nat,old: {n == Nat.add(d,same) : Nat},new: {m == Nat.add(i,same) : Nat}}

def order_case(+d: Nat,+i: Nat,+n: Nat,+m: Nat,over: Bool,
  +h: {Nat.is_lt(n,d) == over : Bool},diag: {Nat.add(d,m) == Nat.add(i,n) : Nat},budget: N.le(Nat.add(d,i),Nat.add(n,m))) -> N.le(d,n):
  match over:
    case False{}: N.le_of_not_lt(n,d,h)
    case True{}:
      +more = N.add_lt_add_right(n,d,m,h)
      +exchanged : N.lt(Nat.add(m,n),Nat.add(i,n)) = (
        %N.add_comm(n,m) : N.lt(_,Nat.add(i,n)); %diag : N.lt(Nat.add(n,m),_); more)
      +both = N.add_lt_add(n,m,d,i,h,N.lt_of_add_lt_add_right(m,i,n,exchanged))
      Empty.absurd(N.le(d,n),N.lt_irrefl(Nat.add(n,m))(N.lt_of_lt_of_le(Nat.add(n,m),Nat.add(d,i),Nat.add(n,m),both,budget)))

def residual(+n: Nat,+m: Nat,+d: Nat,+i: Nat,+diag: {Nat.add(d,m) == Nat.add(i,n) : Nat},budget: N.le(Nat.add(d,i),Nat.add(n,m))) -> Counts<n,m,d,i>:
  +s = Nat.sub(n,d)
  +e = P.add_sub(d,n,order_case(d,i,n,m,Nat.is_lt(n,d),{==},diag,budget))
  +erase : {Nat.add(d,m) == Nat.add(d,Nat.add(i,s)) : Nat} = (
    %Equal.sym(Nat,Nat.add(d,Nat.add(i,s)),Nat.add(Nat.add(d,i),s),Equal.sym(Nat,Nat.add(Nat.add(d,i),s),Nat.add(d,Nat.add(i,s)),N.add_assoc(d,i,s))) : {Nat.add(d,m) == _ : Nat};
    %N.add_comm(i,d) : {Nat.add(d,m) == Nat.add(_,s) : Nat};
    %Equal.sym(Nat,Nat.add(Nat.add(i,d),s),Nat.add(i,Nat.add(d,s)),N.add_assoc(i,d,s)) : {Nat.add(d,m) == _ : Nat};
    %Equal.sym(Nat,Nat.add(d,s),n,e) : {Nat.add(d,m) == Nat.add(i,_) : Nat}; diag)
  Residual{s,Equal.sym(Nat,Nat.add(d,s),n,e),N.le_antisymm(m,Nat.add(i,s),V.cancel_le(d,m,Nat.add(i,s),(%erase : N.le(Nat.add(d,m),_); N.le_refl(Nat.add(d,m)))),
    V.cancel_le(d,Nat.add(i,s),m,(%erase : N.le(_,Nat.add(d,m)); N.le_refl(Nat.add(d,m)))))}
