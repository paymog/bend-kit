import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-frontier-proof.bend as F
import ./myers-history-proof.bend as H
import ./myers-match-proof.bend as M
import ./myers-clip-proof.bend as C
import ./myers-trim-proof.bend as Trim
import bend-mathlib@0.8.0.0/nat.bend as N

def deletes(es: C.Edits()) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{T.Del{_},t}: 1n+deletes(t)
    case Con{_,t}: deletes(t)

def inserts(es: C.Edits()) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{T.Ins{_},t}: 1n+inserts(t)
    case Con{_,t}: inserts(t)

def sames(es: C.Edits()) -> Nat:
  match es:
    case Nil{}: 0n
    case Con{T.Same{_,_},t}: 1n+sames(t)
    case Con{_,t}: sames(t)

def successor(+a: Nat,+b: Nat,+c: Nat,e: {Nat.add(a,b) == c : Nat}) -> {Nat.add(a,1n+b) == 1n+c : Nat}:
  Equal.trans(Nat,Nat.add(a,1n+b),1n+Nat.add(a,b),1n+c,N.add_succ(a,b),Equal.cong(Nat,Nat,v => 1n+v,Nat.add(a,b),c,e))

def cost(es: C.Edits()) -> {Nat.add(deletes(es),inserts(es)) == I.price(es) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{_},+t}: Equal.cong(Nat,Nat,v => 1n+v,Nat.add(deletes(t),inserts(t)),I.price(t),cost(t))
    case Con{T.Ins{_},+t}: successor(deletes(t),inserts(t),I.price(t),cost(t))
    case Con{T.Same{_,_},t}: cost(t)

def old_count(es: C.Edits()) -> {Nat.add(deletes(es),sames(es)) == Trim.size(T.before(Char,es)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{_},+t}: Equal.cong(Nat,Nat,v => 1n+v,Nat.add(deletes(t),sames(t)),Trim.size(T.before(Char,t)),old_count(t))
    case Con{T.Ins{_},t}: old_count(t)
    case Con{T.Same{_,_},+t}: successor(deletes(t),sames(t),Trim.size(T.before(Char,t)),old_count(t))

def new_count(es: C.Edits()) -> {Nat.add(inserts(es),sames(es)) == Trim.size(T.after(Char,es)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{_},t}: new_count(t)
    case Con{T.Ins{_},+t}: Equal.cong(Nat,Nat,v => 1n+v,Nat.add(inserts(t),sames(t)),Trim.size(T.after(Char,t)),new_count(t))
    case Con{T.Same{_,_},+t}: successor(inserts(t),sames(t),Trim.size(T.after(Char,t)),new_count(t))

def total_room(+s: Nat,+len: Nat,+f: Nat,h: N.le(Nat.add(s,1n+len),f)) -> N.le(1n+Nat.add(s,len),f):
  %N.add_succ(s,len) : N.le(_,f)
  h

def drop_one(+s: Nat,+len: Nat,+f: Nat,h: N.le(Nat.add(s,1n+len),f)) -> N.le(Nat.add(s,len),f):
  +q = Nat.add(s,len)
  N.le_trans(q,1n+q,f,N.le_succ(q),total_room(s,len,f,h))

def fit_same(+s: Nat,+len: Nat,+f: Nat,h: N.le(1n+Nat.add(s,len),f)) -> N.le(1n+s,f):
  N.le_trans(1n+s,1n+Nat.add(s,len),f,N.succ_le_succ(s,Nat.add(s,len),N.le_add_right(s,len)),h)

def equal_head(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+s: Nat,+x: Char,+y: Char,+t: C.Chars(),+u: C.Chars(),
  old: {M.drop(a,Nat.add(d,s)) == x <> t : C.Chars()},new: {M.drop(b,Nat.add(i,s)) == y <> u : C.Chars()},ok: {Char.is_eq(x,y) == True{} : Bool}) ->
  {M.test(a,b,d,i,s) == True{} : Bool}:
  %Equal.sym(C.Chars(),M.drop(a,Nat.add(d,s)),x <> t,old) : {M.pair(_,M.drop(b,Nat.add(i,s))) == True{} : Bool}
  %Equal.sym(C.Chars(),M.drop(b,Nat.add(i,s)),y <> u,new) : {M.pair(x <> t,_) == True{} : Bool}
  ok

def scan(+a: C.Chars(),+b: C.Chars(),+ra: C.Chars(),+rb: C.Chars(),+f: Nat,+es: C.Edits(),+d: Nat,+i: Nat,+s: Nat,
  +old: {M.drop(a,Nat.add(d,s)) == Trim.cat(T.before(Char,es),ra) : C.Chars()},+new: {M.drop(b,Nat.add(i,s)) == Trim.cat(T.after(Char,es),rb) : C.Chars()},
  room: N.le(Nat.add(s,Trim.size(T.before(Char,es))),f),same: I.Aligned(es),path: F.Path<(x => y => z => M.test(a,b,x,y,z)),f,d,i,s>) ->
  F.Path<(x => y => z => M.test(a,b,x,y,z)),f,Nat.add(deletes(es),d),Nat.add(inserts(es),i),Nat.add(sames(es),s)>:
  match es:
    case Nil{}: path
    case Con{T.Del{+x},+t}:
      +prefix = Nat.add(d,s)
      %N.add_succ(deletes(t),d) : F.Path<(x0 => y => z => M.test(a,b,x0,y,z)),f,_,Nat.add(inserts(t),i),Nat.add(sames(t),s)>
      scan(a,b,ra,rb,f,t,1n+d,i,s,M.drop_next(a,0n,prefix,x,Trim.cat(T.before(Char,t),ra),old),new,drop_one(s,Trim.size(T.before(Char,t)),f,room),same,
        H.delete((x0 => y => z => M.test(a,b,x0,y,z)),f,d,i,s,path))
    case Con{T.Ins{+y},+t}:
      +prefix = Nat.add(i,s)
      %N.add_succ(inserts(t),i) : F.Path<(x => y0 => z => M.test(a,b,x,y0,z)),f,Nat.add(deletes(t),d),_,Nat.add(sames(t),s)>
      scan(a,b,ra,rb,f,t,d,1n+i,s,old,M.drop_next(b,0n,prefix,y,Trim.cat(T.after(Char,t),rb),new),room,same,
        H.insert((x => y0 => z => M.test(a,b,x,y0,z)),f,d,i,s,path))
    case Con{T.Same{+x,+y},+t}:
      (eq,tail) = same
      +u = Trim.cat(T.before(Char,t),ra)
      +v = Trim.cat(T.after(Char,t),rb)
      +fit = total_room(s,Trim.size(T.before(Char,t)),f,room)
      %N.add_succ(sames(t),s) : F.Path<(x0 => y0 => z => M.test(a,b,x0,y0,z)),f,Nat.add(deletes(t),d),Nat.add(inserts(t),i),_>
      scan(a,b,ra,rb,f,t,d,i,1n+s,M.drop_next(a,d,s,x,u,old),M.drop_next(b,i,s,y,v,new),fit,tail,
        H.matched((x0 => y0 => z => M.test(a,b,x0,y0,z)),f,d,i,s,fit_same(s,Trim.size(T.before(Char,t)),f,fit),equal_head(a,b,d,i,s,x,y,u,v,old,new,eq),path))

def replay(+es: C.Edits(),+ra: C.Chars(),+rb: C.Chars(),+f: Nat,fit: N.le(Trim.size(T.before(Char,es)),f),same: I.Aligned(es)) ->
  F.Path<(x => y => z => M.test(Trim.cat(T.before(Char,es),ra),Trim.cat(T.after(Char,es),rb),x,y,z)),f,deletes(es),inserts(es),sames(es)>:
  +a = Trim.cat(T.before(Char,es),ra)
  +b = Trim.cat(T.after(Char,es),rb)
  %N.add_zero(deletes(es)) : F.Path<(x => y => z => M.test(a,b,x,y,z)),f,_,inserts(es),sames(es)>
  %N.add_zero(inserts(es)) : F.Path<(x => y => z => M.test(a,b,x,y,z)),f,Nat.add(deletes(es),0n),_,sames(es)>
  %N.add_zero(sames(es)) : F.Path<(x => y => z => M.test(a,b,x,y,z)),f,Nat.add(deletes(es),0n),Nat.add(inserts(es),0n),_>
  scan(a,b,ra,rb,f,es,0n,0n,0n,C.drop_zero(a),C.drop_zero(b),fit,same,H.begin((x => y => z => M.test(a,b,x,y,z)),f))

def bounded(+es: C.Edits(),+ra: C.Chars(),+rb: C.Chars(),+f: Nat,fit: N.le(Trim.size(T.before(Char,es)),f),same: I.Aligned(es)) ->
  N.le(sames(es),F.best(~M.Inputs,~M.probe,M.Inputs{Trim.cat(T.before(Char,es),ra),Trim.cat(T.after(Char,es),rb)},f,deletes(es),inserts(es))):
  F.upper(~M.Inputs,~M.probe,M.Inputs{Trim.cat(T.before(Char,es),ra),Trim.cat(T.after(Char,es),rb)},deletes(es),inserts(es),sames(es),f,replay(es,ra,rb,f,fit,same))
