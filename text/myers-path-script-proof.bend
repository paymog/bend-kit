import Base
import ./indel-model-proof.bend as I
import ./myers-frontier-proof.bend as F
import ./myers-reach-proof.bend as R
import ./myers-match-proof.bend as M
import ./myers-clip-proof.bend as C
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as T
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def take_cat(n: Nat,+m: Nat,+a: C.Chars()) ->
  {T.cat(M.take(a,n),M.take(M.drop(a,n),m)) == M.take(a,Nat.add(n,m)) : C.Chars()}:
  match n a:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: {==}
    case 1n+p Nil{}: {==}
    case 1n+ +p Con{+x,+t}:
      S.cons(x,T.cat(M.take(t,p),M.take(M.drop(t,p),m)),M.take(t,Nat.add(p,m)),take_cat(p,m,t))

def app_nil(a: C.Chars()) -> {T.cat(a,Nil{}) == a : C.Chars()}:
  match a:
    case Nil{}: {==}
    case Con{+x,+t}: S.cons(x,T.cat(t,Nil{}),t,app_nil(t))

def from_exact(+a: C.Chars(),+b: C.Chars(),+n: Nat,w: I.Witness(a,b,n)) -> S.Budget(a,b,n):
  (n,(N.le_refl(n),w))

def del_one(a: C.Chars()) -> S.Budget(M.take(a,1n),Nil{},1n):
  match a:
    case Nil{}: (0n,({==},I.all_del(Nil{})))
    case Con{+x,+t}:
      %Equal.sym(C.Chars(),M.take(t,0n),Nil{},M.take_zero(t)) : S.Budget(x <> _,Nil{},1n)
      from_exact(x <> Nil{},Nil{},1n,I.all_del(x <> Nil{}))

def ins_one(a: C.Chars()) -> S.Budget(Nil{},M.take(a,1n),1n):
  match a:
    case Nil{}: (0n,({==},I.all_ins(Nil{})))
    case Con{+x,+t}:
      %Equal.sym(C.Chars(),M.take(t,0n),Nil{},M.take_zero(t)) : S.Budget(Nil{},x <> _,1n)
      from_exact(Nil{},x <> Nil{},1n,I.all_ins(x <> Nil{}))

def add_one(+a: Nat) -> {Nat.add(a,1n) == 1n+a : Nat}:
  Equal.trans(Nat,Nat.add(a,1n),1n+Nat.add(a,0n),1n+a,N.add_succ(a,0n),
    Equal.cong(Nat,Nat,v => 1n+v,Nat.add(a,0n),a,N.add_zero(a)))

def successor(+a: C.Chars(),+d: Nat,+s: Nat) ->
  {T.cat(M.take(a,Nat.add(d,s)),M.take(M.drop(a,Nat.add(d,s)),1n)) == M.take(a,1n+Nat.add(d,s)) : C.Chars()}:
  +n = Nat.add(d,s)
  %add_one(n) : {T.cat(M.take(a,n),M.take(M.drop(a,n),1n)) == M.take(a,_) : C.Chars()}
  take_cat(n,1n,a)

def delete(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,w: S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i))) ->
  S.Budget(M.take(a,Nat.add(1n+d,s)),M.take(b,Nat.add(i,s)),Nat.add(1n+d,i)):
  +p = M.take(a,Nat.add(d,s))
  +q = M.take(b,Nat.add(i,s))
  +next = M.drop(a,Nat.add(d,s))
  +lim = Nat.add(d,i)
  %successor(a,d,s) : S.Budget(_,q,1n+lim)
  %app_nil(q) : S.Budget(T.cat(p,M.take(next,1n)),_,1n+lim)
  %add_one(lim) : S.Budget(T.cat(p,M.take(next,1n)),T.cat(q,Nil{}),_)
  S.both(p,q,M.take(next,1n),Nil{},lim,1n,w,del_one(next))

def insert(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,w: S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i))) ->
  S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(1n+i,s)),Nat.add(d,1n+i)):
  +p = M.take(a,Nat.add(d,s))
  +q = M.take(b,Nat.add(i,s))
  +next = M.drop(b,Nat.add(i,s))
  +lim = Nat.add(d,i)
  %successor(b,i,s) : S.Budget(p,_,Nat.add(d,1n+i))
  %app_nil(p) : S.Budget(_,T.cat(q,M.take(next,1n)),Nat.add(d,1n+i))
  %Equal.sym(Nat,Nat.add(d,1n+i),1n+lim,N.add_succ(d,i)) : S.Budget(T.cat(p,Nil{}),T.cat(q,M.take(next,1n)),_)
  %add_one(lim) : S.Budget(T.cat(p,Nil{}),T.cat(q,M.take(next,1n)),_)
  S.both(p,q,Nil{},M.take(next,1n),lim,1n,w,ins_one(next))

def run_cut(+a: C.Chars(),+d: Nat,+s: Nat,+n: Nat) ->
  {T.cat(M.take(a,Nat.add(d,s)),M.take(M.drop(a,Nat.add(d,s)),n)) == M.take(a,Nat.add(d,Nat.add(n,s))) : C.Chars()}:
  +u = Nat.add(d,s)
  %Equal.sym(Nat,Nat.add(n,s),Nat.add(s,n),N.add_comm(n,s)) : {T.cat(M.take(a,u),M.take(M.drop(a,u),n)) == M.take(a,Nat.add(d,_)) : C.Chars()}
  %N.add_assoc(d,s,n) : {T.cat(M.take(a,u),M.take(M.drop(a,u),n)) == M.take(a,_) : C.Chars()}
  take_cat(u,n,a)

def extend(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,+n: Nat,w: S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)),
  run: R.Run((z => M.test(a,b,d,i,z)),n,s)) -> S.Budget(M.take(a,Nat.add(d,Nat.add(n,s))),M.take(b,Nat.add(i,Nat.add(n,s))),Nat.add(d,i)):
  +old = M.take(a,Nat.add(d,s))
  +new = M.take(b,Nat.add(i,s))
  +tail_a = M.take(M.drop(a,Nat.add(d,s)),n)
  +tail_b = M.take(M.drop(b,Nat.add(i,s)),n)
  +lim = Nat.add(d,i)
  %run_cut(a,d,s,n) : S.Budget(_,M.take(b,Nat.add(i,Nat.add(n,s))),lim)
  %run_cut(b,i,s,n) : S.Budget(T.cat(old,tail_a),_,lim)
  %N.add_zero(lim) : S.Budget(T.cat(old,tail_a),T.cat(new,tail_b),_)
  S.both(old,new,tail_a,tail_b,lim,0n,w,from_exact(tail_a,tail_b,0n,M.matched(n,a,b,d,i,s,run)))

def origin(+a: C.Chars(),+b: C.Chars(),+s: Nat,run: R.Run((z => M.test(a,b,0n,0n,z)),s,0n)) -> S.Budget(M.take(a,s),M.take(b,s),0n):
  w = from_exact(M.take(M.drop(a,0n),s),M.take(M.drop(b,0n),s),0n,M.matched(s,a,b,0n,0n,0n,run))
  %C.drop_zero(a) : S.Budget(M.take(_,s),M.take(b,s),0n)
  %C.drop_zero(b) : S.Budget(M.take(M.drop(a,0n),s),M.take(_,s),0n)
  w

def replay_count(fuel: Nat,+d: Nat,+i: Nat,+s: Nat,+a: C.Chars(),+b: C.Chars(),+f: Nat,
  path: F.Path<(x => y => z => M.test(a,b,x,y,z)),f,d,i,s>,credit: N.le(Nat.add(d,i),fuel)) ->
  S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)):
  match fuel path:
    case _ F.Origin{de,ie,_,snake}:
      %Equal.sym(Nat,d,0n,de) : S.Budget(M.take(a,Nat.add(_,s)),M.take(b,Nat.add(i,s)),Nat.add(_,i))
      %Equal.sym(Nat,i,0n,ie) : S.Budget(M.take(a,s),M.take(b,Nat.add(_,s)),_)
      origin(a,b,s,snake)
    case 0n F.Delete{+dp,_,_,de,_,_,_,_}:
      Empty.absurd(S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)),P.ft(F.delete_height(d,i,dp,0n,de,credit)))
    case 0n F.Insert{+ip,_,_,ie,_,_,_,_}:
      Empty.absurd(S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)),P.ft(F.insert_height(d,i,ip,0n,ie,credit)))
    case 1n+ +g F.Delete{+dp,+from,+n,+de,se,prev,_,snake}:
      %Equal.sym(Nat,d,1n+dp,de) : S.Budget(M.take(a,Nat.add(_,s)),M.take(b,Nat.add(i,s)),Nat.add(_,i))
      %Equal.sym(Nat,s,Nat.add(n,from),se) : S.Budget(M.take(a,Nat.add(1n+dp,_)),M.take(b,Nat.add(i,_)),Nat.add(1n+dp,i))
      +remaining = N.le_of_succ_le_succ(Nat.add(dp,i),g,F.delete_height(d,i,dp,1n+g,de,credit))
      extend(a,b,1n+dp,i,from,n,delete(a,b,dp,i,from,replay_count(g,dp,i,from,a,b,f,prev,remaining)),snake)
    case 1n+ +g F.Insert{+ip,+from,+n,+ie,se,prev,_,snake}:
      %Equal.sym(Nat,i,1n+ip,ie) : S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(_,s)),Nat.add(d,_))
      %Equal.sym(Nat,s,Nat.add(n,from),se) : S.Budget(M.take(a,Nat.add(d,_)),M.take(b,Nat.add(1n+ip,_)),Nat.add(d,1n+ip))
      +remaining = N.le_of_succ_le_succ(Nat.add(d,ip),g,F.insert_height(d,i,ip,1n+g,ie,credit))
      extend(a,b,d,1n+ip,from,n,insert(a,b,d,ip,from,replay_count(g,d,ip,from,a,b,f,prev,remaining)),snake)

def replay(+d: Nat,+i: Nat,+s: Nat,+a: C.Chars(),+b: C.Chars(),+f: Nat,path: F.Path<(x => y => z => M.test(a,b,x,y,z)),f,d,i,s>) ->
  S.Budget(M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),Nat.add(d,i)):
  +credit = Nat.add(d,i)
  replay_count(credit,d,i,s,a,b,f,path,N.le_refl(credit))

def attained(+a: C.Chars(),+b: C.Chars(),+f: Nat,+d: Nat,+i: Nat) ->
  S.Budget(M.take(a,Nat.add(d,F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i))),
    M.take(b,Nat.add(i,F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i))),Nat.add(d,i)):
  +inputs : M.Inputs = M.Inputs{a,b}
  replay(d,i,F.best(~M.Inputs,~M.probe,inputs,f,d,i),a,b,f,F.attained(~M.Inputs,~M.probe,inputs,f,d,i))
