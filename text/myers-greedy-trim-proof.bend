import Base
import ./distance-metric-proof.bend as D
import ./myers-clip-proof.bend as C
import ./myers-frontier-proof.bend as F
import ./myers-index-probe-proof.bend as W
import ./myers-match-proof.bend as M
import ./myers-odd-split-proof.bend as Odd
import ./myers-reach-proof.bend as R
import ./myers-trim-proof.bend as Trim
import ./myers-snake-stop-proof.bend as Stop
import bend-mathlib@0.8.0.0/list.bend as ListL
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

type Prefix<-a: C.Chars(),-b: C.Chars(),-n: Nat> is Data:
  Prefix{shared: C.Chars(),old: C.Chars(),new: C.Chars(),len: {W.width(shared) == n : Nat},
    before: {a == Trim.cat(shared,old) : C.Chars()},after: {b == Trim.cat(shared,new) : C.Chars()}}

def push(+x: Char,+y: Char,+a: C.Chars(),+b: C.Chars(),+n: Nat,eq: {Char.is_eq(x,y) == True{} : Bool},take: Prefix<a,b,n>) -> Prefix<x <> a,y <> b,1n+n>:
  Prefix{+pre,+ls,+rs,len,ea,eb} = take
  Prefix{x <> pre,ls,rs,Equal.cong(Nat,Nat,k => 1n+k,W.width(pre),n,len),
    Equal.cong(C.Chars(),C.Chars(),xs => x <> xs,a,Trim.cat(pre,ls),ea),
    Equal.trans(C.Chars(),y <> b,x <> b,x <> Trim.cat(pre,rs),
      Equal.cong(Char,C.Chars(),z => z <> b,y,x,Equal.sym(Char,x,y,D.char_true(x,y,eq))),Equal.cong(C.Chars(),C.Chars(),xs => x <> xs,b,Trim.cat(pre,rs),eb))}

def advance_pair(+a: C.Chars(),+b: C.Chars(),+p: Nat,+n: Nat,ls: C.Chars(),rs: C.Chars(),
  ea: {M.drop(a,p) == ls : C.Chars()},eb: {M.drop(b,p) == rs : C.Chars()},h: {M.pair(ls,rs) == True{} : Bool},
  next: @+xs: C.Chars() -> @+ys: C.Chars() -> {M.drop(a,1n+p) == xs : C.Chars()} -> {M.drop(b,1n+p) == ys : C.Chars()} -> Prefix<xs,ys,n>) -> Prefix<ls,rs,1n+n>:
  match ls rs:
    case Nil{} _: Empty.absurd(Prefix<Nil{},rs,1n+n>,P.ft(h))
    case Con{+x,+xs} Nil{}: Empty.absurd(Prefix<x <> xs,Nil{},1n+n>,P.ft(h))
    case Con{+x,+xs} Con{+y,+ys}:
      push(x,y,xs,ys,n,h,next(xs,ys,M.drop_next(a,0n,p,x,xs,ea),M.drop_next(b,0n,p,y,ys,eb)))

def snake_step(+a: C.Chars(),+b: C.Chars(),+p: Nat,+n: Nat,+ls: C.Chars(),+rs: C.Chars(),
  +ea: {M.drop(a,p) == ls : C.Chars()},+eb: {M.drop(b,p) == rs : C.Chars()},ok: {M.test(a,b,0n,0n,p) == True{} : Bool},
  next: @+xs: C.Chars() -> @+ys: C.Chars() -> {M.drop(a,1n+p) == xs : C.Chars()} -> {M.drop(b,1n+p) == ys : C.Chars()} -> Prefix<xs,ys,n>) -> Prefix<ls,rs,1n+n>:
  +h : {M.pair(ls,rs) == True{} : Bool} = (%ea : {M.pair(_,rs) == True{} : Bool}; %eb : {M.pair(M.drop(a,p),_) == True{} : Bool}; ok)
  advance_pair(a,b,p,n,ls,rs,ea,eb,h,next)

def scan(n: Nat,+a: C.Chars(),+b: C.Chars(),+p: Nat,+ls: C.Chars(),+rs: C.Chars(),
  ea: {M.drop(a,p) == ls : C.Chars()},eb: {M.drop(b,p) == rs : C.Chars()},run: R.Run((j => M.test(a,b,0n,0n,j)),n,p)) -> Prefix<ls,rs,n>:
  match n:
    case 0n: Prefix{Nil{},ls,rs,{==},{==},{==}}
    case 1n+ +k:
      (cur,rest) = run
      snake_step(a,b,p,k,ls,rs,ea,eb,cur,
        +xs => +ys => eql => eqr => scan(k,a,b,1n+p,xs,ys,eql,eqr,rest))

def from_reach(+a: C.Chars(),+b: C.Chars(),+fuel: Nat,+end: Nat,proof: R.Found<(j => M.test(a,b,0n,0n,j)),0n,fuel,end>) -> Prefix<a,b,end>:
  R.Found{+n,_,land,run} = proof
  +e = Equal.trans(Nat,n,Nat.add(n,0n),end,Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)),land)
  %e : Prefix<a,b,_>
  scan(n,a,b,0n,a,b,C.drop_zero(a),C.drop_zero(b),run)

def initial(+a: C.Chars(),+b: C.Chars(),+fuel: Nat) -> Prefix<a,b,Odd.end(a,b,fuel,0n,0n)>:
  +env : M.Inputs = M.Inputs{a,b}
  from_reach(a,b,fuel,Odd.end(a,b,fuel,0n,0n),R.attained(~F.At<M.Inputs>,~F.at(~M.Inputs,~M.probe),F.At{env,0n,0n},fuel,0n))

def tail(+a: C.Chars(),+pre: C.Chars(),+x: C.Chars(),+n: Nat,len: {W.width(pre) == n : Nat},e: {a == Trim.cat(pre,x) : C.Chars()}) -> {M.drop(a,n) == x : C.Chars()}:
  %len : {M.drop(a,_) == x : C.Chars()}
  %Equal.sym(C.Chars(),a,Trim.cat(pre,x),e) : {M.drop(_,W.width(pre)) == x : C.Chars()}
  Trim.drop_prefix(pre,x)

def has_rest(+a: C.Chars(),+pre: C.Chars(),+x: C.Chars(),+n: Nat,len: {W.width(pre) == n : Nat},e: {a == Trim.cat(pre,x) : C.Chars()},
  remains: N.lt(0n,W.width(x))) -> N.lt(n,W.width(a)):
  %len : N.lt(_,W.width(a))
  %Equal.sym(C.Chars(),a,Trim.cat(pre,x),e) : N.lt(W.width(pre),W.width(_))
  %Equal.sym(Nat,W.width(Trim.cat(pre,x)),Nat.add(W.width(pre),W.width(x)),ListL.length_append(&2,Char,pre,x)) : N.lt(W.width(pre),_)
  %N.add_zero(W.width(pre)) : N.lt(_,Nat.add(W.width(pre),W.width(x)))
  N.add_lt_add_left(0n,W.width(x),W.width(pre),remains)

def stopped(+a: C.Chars(),+b: C.Chars(),+pre: C.Chars(),+x: C.Chars(),+y: C.Chars(),+n: Nat,
  +len: {W.width(pre) == n : Nat},+ea: {a == Trim.cat(pre,x) : C.Chars()},eb: {b == Trim.cat(pre,y) : C.Chars()},
  +reach: {n == Odd.end(a,b,W.width(a),0n,0n) : Nat},remains: N.lt(0n,W.width(x))) -> {M.pair(x,y) == False{} : Bool}:
  +s = Odd.end(a,b,W.width(a),0n,0n)
  +f : N.lt(s,W.width(a)) = (%reach : N.lt(_,W.width(a)); has_rest(a,pre,x,n,len,ea,remains))
  +env : M.Inputs = M.Inputs{a,b}
  %tail(a,pre,x,n,len,ea) : {M.pair(_,y) == False{} : Bool}
  %tail(b,pre,y,n,len,eb) : {M.pair(M.drop(a,n),_) == False{} : Bool}
  %Equal.sym(Nat,n,s,reach) : {M.pair(M.drop(a,_),M.drop(b,_)) == False{} : Bool}
  Stop.stop(~M.Inputs,~M.probe,env,W.width(a),0n,0n,f)
