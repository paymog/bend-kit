import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-match-proof.bend as M
import ./myers-reach-proof.bend as R
import ./myers-script-path-proof.bend as Path
import ./myers-splice-proof.bend as S
import ./myers-trim-proof.bend as Trim
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

type Counted<-a: C.Chars(),-b: C.Chars(),-s: Nat> is Type:
  Counted{es: C.Edits(),old: {T.before(Char,es) == a : C.Chars()},new: {T.after(Char,es) == b : C.Chars()},aligned: I.Aligned(es),count: {Path.sames(es) == s : Nat}}

def sum(es: C.Edits(),+t: C.Edits()) -> {Path.sames(S.append(es,t)) == Nat.add(Path.sames(es),Path.sames(t)) : Nat}:
  match es:
    case Nil{}: {==}
    case Con{T.Del{_},rest}: sum(rest,t)
    case Con{T.Ins{_},rest}: sum(rest,t)
    case Con{T.Same{_,_},+rest}:
      Equal.cong(Nat,Nat,n => 1n+n,Path.sames(S.append(rest,t)),Nat.add(Path.sames(rest),Path.sames(t)),sum(rest,t))

def together(+x: C.Edits(),+y: C.Edits(),+d: Nat,+e: Nat,a: {Path.sames(x) == d : Nat},b: {Path.sames(y) == e : Nat}) ->
  {Path.sames(S.append(x,y)) == Nat.add(d,e) : Nat}:
  %a : {Path.sames(S.append(x,y)) == Nat.add(_,e) : Nat}
  %b : {Path.sames(S.append(x,y)) == Nat.add(Path.sames(x),_) : Nat}
  sum(x,y)

def both(+a: C.Chars(),+b: C.Chars(),+c: C.Chars(),+d: C.Chars(),+s: Nat,+t: Nat,w: Counted<a,b,s>,v: Counted<c,d,t>) ->
  Counted<Trim.cat(a,c),Trim.cat(b,d),Nat.add(s,t)>:
  match w v:
    case Counted{+x,ea,eb,hx,cx} Counted{+y,ec,ed,hy,cy}:
      +z = S.append(x,y)
      Counted{z,S.projection(T.before(Char,x),T.before(Char,y),a,c,T.before(Char,z),ea,ec,S.before(x,y)),
        S.projection(T.after(Char,x),T.after(Char,y),b,d,T.after(Char,z),eb,ed,S.after(x,y)),S.aligned(x,y,hx,hy),together(x,y,s,t,cx,cy)}

def no_sames(+n: Nat,+s: Nat,e: {Nat.add(n,s) == 0n : Nat}) -> {s == 0n : Nat}:
  N.le_antisymm(s,0n,(%e : N.le(s,_); N.le_add_left(s,n)),N.zero_le(s))

def deleted(+a: C.Chars(),w: I.Witness(a,Nil{},Trim.size(a))) -> Counted<a,Nil{},0n>:
  match w:
    case Tuple{+es,Tuple{ea,Tuple{+eb,Tuple{_,h}}}}:
      Counted{es,ea,eb,h,no_sames(Path.inserts(es),Path.sames(es),
        (%eb : {Nat.add(Path.inserts(es),Path.sames(es)) == Trim.size(_) : Nat}; Path.new_count(es)))}

def inserted(+b: C.Chars(),w: I.Witness(Nil{},b,Trim.size(b))) -> Counted<Nil{},b,0n>:
  match w:
    case Tuple{+es,Tuple{+ea,Tuple{eb,Tuple{_,h}}}}:
      Counted{es,ea,eb,h,no_sames(Path.deletes(es),Path.sames(es),
        (%ea : {Nat.add(Path.deletes(es),Path.sames(es)) == Trim.size(_) : Nat}; Path.old_count(es)))}

def width_step(da: C.Chars(),+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+n: Nat,
  e: {M.drop(a,Nat.add(d,p)) == da : C.Chars()},ok: {M.pair(da,M.drop(b,Nat.add(i,p))) == True{} : Bool},
  width: {Trim.size(M.take(M.drop(a,Nat.add(d,1n+p)),n)) == n : Nat}) -> {Trim.size(M.take(da,1n+n)) == 1n+n : Nat}:
  match da:
    case Nil{}: Empty.absurd({0n == 1n+n : Nat},P.ft(ok))
    case Con{+x,+t}:
      Equal.cong(Nat,Nat,k => 1n+k,Trim.size(M.take(t,n)),n,
        (%M.drop_next(a,d,p,x,t,e) : {Trim.size(M.take(_,n)) == n : Nat}; width))

def width_run(n: Nat,+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,run: R.Run((z => M.test(a,b,d,i,z)),n,p)) ->
  {Trim.size(M.take(M.drop(a,Nat.add(d,p)),n)) == n : Nat}:
  match n:
    case 0n:
      %Equal.sym(C.Chars(),M.take(M.drop(a,Nat.add(d,p)),0n),Nil{},M.take_zero(M.drop(a,Nat.add(d,p)))) : {Trim.size(_) == 0n : Nat}
      {==}
    case 1n+ +k:
      (h,t) = run
      width_step(M.drop(a,Nat.add(d,p)),a,b,d,i,p,k,{==},h,width_run(k,a,b,d,i,1n+p,t))

def matched(+a: C.Chars(),+b: C.Chars(),+n: Nat,width: {Trim.size(a) == n : Nat},w: I.Witness(a,b,0n)) -> Counted<a,b,n>:
  match w:
    case Tuple{+es,Tuple{+ea,Tuple{eb,Tuple{price,h}}}}:
      +d = Path.deletes(es)
      +i = Path.inserts(es)
      +s = Path.sames(es)
      +zero : {d == 0n : Nat} = N.le_antisymm(d,0n,(%price : N.le(d,_); %Path.cost(es) : N.le(d,_); N.le_add_right(d,i)),N.zero_le(d))
      +sc : {s == n : Nat} = (%zero : {Nat.add(_,s) == n : Nat}; %width : {Nat.add(d,s) == _ : Nat}; %ea : {Nat.add(d,s) == Trim.size(_) : Nat}; Path.old_count(es))
      Counted{es,ea,eb,h,sc}

def run(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+n: Nat,+matches: R.Run((z => M.test(a,b,d,i,z)),n,p)) ->
  Counted<M.take(M.drop(a,Nat.add(d,p)),n),M.take(M.drop(b,Nat.add(i,p)),n),n>:
  matched(M.take(M.drop(a,Nat.add(d,p)),n),M.take(M.drop(b,Nat.add(i,p)),n),n,width_run(n,a,b,d,i,p,matches),M.matched(n,a,b,d,i,p,matches))
