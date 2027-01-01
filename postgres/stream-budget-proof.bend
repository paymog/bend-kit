import Base
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ./feed-view-proof.bend as V
import ./stream-schedule.bend as S
import ../bytes/append-proof.bend as A
import ../lemmas/array.bend as T
import bend-mathlib@0.8.0.0/nat.bend as N

def Canon(actions: S.Actions()) -> Data:
  match actions:
    case Nil{}: Unit
    case Con{S.Pull{},rest}: Canon(rest)
    case Con{S.Feed{n,t},rest}: +Sigma<F.Canon(n,t),_ => Canon(rest)>

def Budget(+la: U32,+s: String,+limit: Nat) -> Data:
  N.lt(Nat.add(Nat.add(U32.to_nat(la),String.length(s)),3n),limit)

def regroup(+a: Nat,+n: U32,+t: T.Tree<U32>,+rest: String) ->
  {Nat.add(a,String.length(F.octets(n,t) ++ rest)) == Nat.add(Nat.add(a,U32.to_nat(n)),String.length(rest)) : Nat}:
  +s = F.octets(n,t)
  +m = String.length(rest)
  Equal.trans(Nat,Nat.add(a,String.length(s ++ rest)),Nat.add(a,Nat.add(U32.to_nat(n),m)),Nat.add(Nat.add(a,U32.to_nat(n)),m),
    Equal.cong(Nat,Nat,x => Nat.add(a,x),String.length(s ++ rest),Nat.add(U32.to_nat(n),m),
      Equal.trans(Nat,String.length(s ++ rest),Nat.add(String.length(s),m),Nat.add(U32.to_nat(n),m),A.length_append(s,rest),
        Equal.cong(Nat,Nat,x => Nat.add(x,m),String.length(s),U32.to_nat(n),V.size(n,t)))),
    Equal.sym(Nat,Nat.add(Nat.add(a,U32.to_nat(n)),m),Nat.add(a,Nat.add(U32.to_nat(n),m)),N.add_assoc(a,U32.to_nat(n),m)))

def feed_room(+a: Nat,+n: U32,+t: T.Tree<U32>,+rest: String,+limit: Nat,
  budget: N.lt(Nat.add(Nat.add(a,String.length(F.octets(n,t) ++ rest)),3n),limit)) -> N.lt(Nat.add(Nat.add(a,U32.to_nat(n)),3n),limit):
  +ab = Nat.add(a,U32.to_nat(n))
  +all = Nat.add(ab,String.length(rest))
  +fit : N.lt(Nat.add(all,3n),limit) = (%regroup(a,n,t,rest) : N.lt(Nat.add(_,3n),limit); budget)
  N.lt_of_le_of_lt(Nat.add(ab,3n),Nat.add(all,3n),limit,N.add_le_add_right(ab,all,3n,N.le_add_right(ab,String.length(rest))),fit)

def loaded(+la: U32,+a: T.Tree<U32>,+i: U32,+s: String,v: K.Span<la,a,i,la,s>) -> N.le(String.length(s),U32.to_nat(la)):
  K.Span{e,_,_} = v
  %Equal.sym(Nat,U32.to_nat(la),Nat.add(U32.to_nat(i),String.length(s)),e) : N.le(String.length(s),_)
  N.le_add_left(String.length(s),U32.to_nat(i))

def feed_next(+la: U32,+a: T.Tree<U32>,+i: U32,+s: String,+n: U32,+t: T.Tree<U32>,+len: U32,+o: T.Tree<U32>,+rest: String,+limit: Nat,
  before: K.Span<la,a,i,la,s>,after: K.Span<len,o,0,len,s ++ F.octets(n,t)>,budget: Budget(la,F.octets(n,t) ++ rest,limit)) -> Budget(len,rest,limit):
  K.Span{edge,_,_} = after
  +m = String.length(rest)
  +old = U32.to_nat(la)
  +k = U32.to_nat(n)
  +u = String.length(s)
  +x = s ++ F.octets(n,t)
  +new = U32.to_nat(len)
  +eq = Equal.trans(Nat,new,String.length(x),Nat.add(u,k),edge,
    Equal.trans(Nat,String.length(x),Nat.add(u,String.length(F.octets(n,t))),Nat.add(u,k),A.length_append(s,F.octets(n,t)),
      Equal.cong(Nat,Nat,z => Nat.add(u,z),String.length(F.octets(n,t)),k,V.size(n,t))))
  +nmax = Nat.add(old,k)
  +f = Nat.add(Nat.add(nmax,m),3n)
  +cap : N.lt(f,limit) = (%regroup(old,n,t,rest) : N.lt(Nat.add(_,3n),limit); budget)
  +le = N.add_le_add_right(u,old,k,loaded(la,a,i,s,before))
  N.lt_of_le_of_lt(Nat.add(Nat.add(new,m),3n),f,limit,
    (%Equal.sym(Nat,new,Nat.add(u,k),eq) : N.le(Nat.add(Nat.add(_,m),3n),f);
     N.add_le_add_right(Nat.add(Nat.add(u,k),m),Nat.add(nmax,m),3n,N.add_le_add_right(Nat.add(u,k),nmax,m,le))),cap)
