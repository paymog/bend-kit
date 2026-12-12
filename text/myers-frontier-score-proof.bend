import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-match-count-proof.bend as Count
import ./myers-match-proof.bend as M
import ./myers-path-script-proof.bend as P
import ./myers-reach-proof.bend as R
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import ../lemmas/perfect.bend as Z
import bend-mathlib@0.8.0.0/nat.bend as N

def delete(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,w: Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>) ->
  Count.Counted<M.take(a,Nat.add(1n+d,s)),M.take(b,Nat.add(i,s)),s>:
  +p = M.take(a,Nat.add(d,s))
  +q = M.take(b,Nat.add(i,s))
  +x = M.take(M.drop(a,Nat.add(d,s)),1n)
  %P.successor(a,d,s) : Count.Counted<_,q,s>
  %P.app_nil(q) : Count.Counted<Trim.cat(p,x),_,s>
  %N.add_zero(s) : Count.Counted<Trim.cat(p,x),Trim.cat(q,Nil{}),_>
  Count.both(p,q,x,Nil{},s,0n,w,Count.deleted(x,I.all_del(x)))

def insert(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,w: Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>) ->
  Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(1n+i,s)),s>:
  +p = M.take(a,Nat.add(d,s))
  +q = M.take(b,Nat.add(i,s))
  +x = M.take(M.drop(b,Nat.add(i,s)),1n)
  %P.app_nil(p) : Count.Counted<_,M.take(b,Nat.add(1n+i,s)),s>
  %P.successor(b,i,s) : Count.Counted<Trim.cat(p,Nil{}),_,s>
  %N.add_zero(s) : Count.Counted<Trim.cat(p,Nil{}),Trim.cat(q,x),_>
  Count.both(p,q,Nil{},x,s,0n,w,Count.inserted(x,I.all_ins(x)))

def slide(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,+n: Nat,w: Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>,
  run: R.Run((z => M.test(a,b,d,i,z)),n,s)) -> Count.Counted<M.take(a,Nat.add(d,Nat.add(n,s))),M.take(b,Nat.add(i,Nat.add(n,s))),Nat.add(n,s)>:
  +p = M.take(a,Nat.add(d,s))
  +q = M.take(b,Nat.add(i,s))
  +x = M.take(M.drop(a,Nat.add(d,s)),n)
  +y = M.take(M.drop(b,Nat.add(i,s)),n)
  %P.run_cut(a,d,s,n) : Count.Counted<_,M.take(b,Nat.add(i,Nat.add(n,s))),Nat.add(n,s)>
  %P.run_cut(b,i,s,n) : Count.Counted<Trim.cat(p,x),_,Nat.add(n,s)>
  %N.add_comm(s,n) : Count.Counted<Trim.cat(p,x),Trim.cat(q,y),_>
  Count.both(p,q,x,y,s,n,w,Count.run(a,b,d,i,s,n,run))

def begin(+a: C.Chars(),+b: C.Chars(),+s: Nat,run: R.Run((z => M.test(a,b,0n,0n,z)),s,0n)) -> Count.Counted<M.take(a,s),M.take(b,s),s>:
  %C.drop_zero(a) : Count.Counted<M.take(_,s),M.take(b,s),s>
  %C.drop_zero(b) : Count.Counted<M.take(M.drop(a,0n),s),M.take(_,s),s>
  Count.run(a,b,0n,0n,0n,s,run)

def replay(fuel: Nat,+d: Nat,+i: Nat,+s: Nat,+a: C.Chars(),+b: C.Chars(),+f: Nat,
  path: F.Path<(x => y => z => M.test(a,b,x,y,z)),f,d,i,s>,credit: N.le(Nat.add(d,i),fuel)) ->
  Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>:
  match fuel path:
    case _ F.Origin{de,ie,_,snake}:
      %Equal.sym(Nat,d,0n,de) : Count.Counted<M.take(a,Nat.add(_,s)),M.take(b,Nat.add(i,s)),s>
      %Equal.sym(Nat,i,0n,ie) : Count.Counted<M.take(a,s),M.take(b,Nat.add(_,s)),s>
      begin(a,b,s,snake)
    case 0n F.Delete{+dp,_,_,de,_,_,_,_}:
      Empty.absurd(Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>,Z.ft(F.delete_height(d,i,dp,0n,de,credit)))
    case 0n F.Insert{+ip,_,_,ie,_,_,_,_}:
      Empty.absurd(Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(i,s)),s>,Z.ft(F.insert_height(d,i,ip,0n,ie,credit)))
    case 1n+ +g F.Delete{+dp,+from,+n,+de,se,prev,_,snake}:
      %Equal.sym(Nat,d,1n+dp,de) : Count.Counted<M.take(a,Nat.add(_,s)),M.take(b,Nat.add(i,s)),s>
      %Equal.sym(Nat,s,Nat.add(n,from),se) : Count.Counted<M.take(a,Nat.add(1n+dp,_)),M.take(b,Nat.add(i,_)),_>
      +remaining = N.le_of_succ_le_succ(Nat.add(dp,i),g,F.delete_height(d,i,dp,1n+g,de,credit))
      slide(a,b,1n+dp,i,from,n,delete(a,b,dp,i,from,replay(g,dp,i,from,a,b,f,prev,remaining)),snake)
    case 1n+ +g F.Insert{+ip,+from,+n,+ie,se,prev,_,snake}:
      %Equal.sym(Nat,i,1n+ip,ie) : Count.Counted<M.take(a,Nat.add(d,s)),M.take(b,Nat.add(_,s)),s>
      %Equal.sym(Nat,s,Nat.add(n,from),se) : Count.Counted<M.take(a,Nat.add(d,_)),M.take(b,Nat.add(1n+ip,_)),_>
      +remaining = N.le_of_succ_le_succ(Nat.add(d,ip),g,F.insert_height(d,i,ip,1n+g,ie,credit))
      slide(a,b,d,1n+ip,from,n,insert(a,b,d,ip,from,replay(g,d,ip,from,a,b,f,prev,remaining)),snake)

def cut(n: Nat,a: C.Chars()) -> {Trim.cat(M.take(a,n),M.drop(a,n)) == a : C.Chars()}:
  match n a:
    case 0n Nil{}: {==}
    case 0n Con{_,_}: {==}
    case 1n+_ Nil{}: {==}
    case 1n+ +j Con{+x,+t}: S.cons(x,Trim.cat(M.take(t,j),M.drop(t,j)),t,cut(j,t))

def whole(+a: C.Chars(),+b: C.Chars(),+x: Nat,+y: Nat,+s: Nat,w: Count.Counted<M.take(a,x),M.take(b,y),s>) -> Count.Counted<a,b,s>:
  +p = M.take(a,x)
  +q = M.take(b,y)
  +u = M.drop(a,x)
  +v = M.drop(b,y)
  witness = Count.both(p,q,u,v,s,0n,w,(%P.app_nil(u) : Count.Counted<_,v,0n>;
    Count.both(u,Nil{},Nil{},v,0n,0n,Count.deleted(u,I.all_del(u)),Count.inserted(v,I.all_ins(v)))))
  %cut(x,a) : Count.Counted<_,b,s>
  %cut(y,b) : Count.Counted<Trim.cat(p,u),_,s>
  %N.add_zero(s) : Count.Counted<Trim.cat(p,u),Trim.cat(q,v),_>
  witness

def attained(+a: C.Chars(),+b: C.Chars(),+f: Nat,+d: Nat,+i: Nat) ->
  Count.Counted<a,b,F.best(~M.Inputs,~M.probe,M.Inputs{a,b},f,d,i)>:
  +e : M.Inputs = M.Inputs{a,b}
  +s = F.best(~M.Inputs,~M.probe,e,f,d,i)
  +fuel = Nat.add(d,i)
  whole(a,b,Nat.add(d,s),Nat.add(i,s),s,replay(fuel,d,i,s,a,b,f,F.attained(~M.Inputs,~M.probe,e,f,d,i),N.le_refl(fuel)))
