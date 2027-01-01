import Base
import ./myers-clip-proof.bend as C
import ./indel-model-proof.bend as I
import ./myers-match-proof.bend as M
import ./myers-splice-proof.bend as S
import ./myers-reverse-proof.bend as R
import ./myers-trim-proof.bend as T
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def take_all(xs: C.Chars()) -> {M.take(xs,T.size(xs)) == xs : C.Chars()}:
  match xs:
    case Nil{}: {==}
    case Con{+h,+t}: Equal.cong(C.Chars(),C.Chars(),z => h <> z,M.take(t,T.size(t)),t,take_all(t))

def contradiction(+a: C.Chars(),+b: C.Chars(),+limit: Nat,budget: S.Budget(a,b,limit),below: N.lt(limit,I.optimal(a,b))) -> Empty:
  (+n,r) = budget
  (fit,w) = r
  +opt = I.optimal(a,b)
  +lt = N.lt_of_le_of_lt(n,limit,opt,fit,below)
  +le = R.witness_bound(a,b,n,w)
  P.ft(Equal.trans(Bool,False{},Nat.is_lt(n,opt),True{},Equal.sym(Bool,Nat.is_lt(n,opt),False{},N.not_lt_of_le(opt,n,le)),lt))
def no_full(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+limit: Nat,
  ex: {x == T.size(a) : Nat},ey: {y == T.size(b) : Nat},budget: S.Budget(M.take(a,x),M.take(b,y),limit),below: N.lt(limit,I.optimal(a,b))) -> Empty:
  +u = M.take(a,x)
  +v = M.take(b,y)
  +fa : {u == a : C.Chars()} = (%Equal.sym(Nat,x,T.size(a),ex) : {M.take(a,_) == a : C.Chars()}; take_all(a))
  +fb : {v == b : C.Chars()} = (%Equal.sym(Nat,y,T.size(b),ey) : {M.take(b,_) == b : C.Chars()}; take_all(b))
  contradiction(a,b,limit,(%fa : S.Budget(_,b,limit); %fb : S.Budget(u,_,limit); budget),below)

def upper(xshort: Bool,yshort: Bool,+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+limit: Nat,
  hx: N.le(x,T.size(a)),hy: N.le(y,T.size(b)),ex: {Nat.is_lt(x,T.size(a)) == xshort : Bool},ey: {Nat.is_lt(y,T.size(b)) == yshort : Bool},
  budget: S.Budget(M.take(a,x),M.take(b,y),limit),below: N.lt(limit,I.optimal(a,b))) -> N.lt(Nat.add(x,y),Nat.add(T.size(a),T.size(b))):
  match xshort yshort:
    case True{} _:
      N.lt_of_lt_of_le(Nat.add(x,y),Nat.add(T.size(a),y),Nat.add(T.size(a),T.size(b)),
        N.add_lt_add_right(x,T.size(a),y,ex),N.add_le_add_left(y,T.size(b),T.size(a),hy))
    case False{} True{}:
      N.lt_of_lt_of_le(Nat.add(x,y),Nat.add(x,T.size(b)),Nat.add(T.size(a),T.size(b)),
        N.add_lt_add_left(y,T.size(b),x,ey),N.add_le_add_right(x,T.size(a),T.size(b),hx))
    case False{} False{}:
      Empty.absurd(N.lt(Nat.add(x,y),Nat.add(T.size(a),T.size(b))),no_full(a,b,x,y,limit,
        N.le_antisymm(x,T.size(a),hx,N.le_of_not_lt(x,T.size(a),ex)),
        N.le_antisymm(y,T.size(b),hy,N.le_of_not_lt(y,T.size(b),ey)),budget,below))

type Interior<-mass: Nat,-total: Nat> is Data:
  Interior{positive: N.lt(0n,mass), before_end: N.lt(mass,total)}

def progress(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,
  hx: N.le(Nat.add(d,s),T.size(a)),hy: N.le(Nat.add(i,s),T.size(b)),positive: N.lt(0n,Nat.add(d,i)),
  budget: S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)),below: N.lt(Nat.add(d,i),I.optimal(a,b))) ->
  Interior<Nat.add(Nat.add(d,s),Nat.add(i,s)),Nat.add(T.size(a),T.size(b))>:
  +x = Nat.add(d,s)
  +y = Nat.add(i,s)
  +cost = Nat.add(d,i)
  Interior{N.lt_of_lt_of_le(0n,cost,Nat.add(x,y),positive,N.add_le_add(d,i,x,y,N.le_add_right(d,s),N.le_add_right(i,s))),
    upper(Nat.is_lt(x,T.size(a)),Nat.is_lt(y,T.size(b)),a,b,x,y,cost,hx,hy,{==},{==},budget,below)}
