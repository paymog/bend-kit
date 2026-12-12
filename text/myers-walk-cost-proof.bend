import Base
import ./text.bend as T
import ./indel-model-proof.bend as I
import ./myers-clip-proof.bend as C
import ./myers-first-round-proof.bend as NatCase
import ./myers-index-probe-proof.bend as W
import ./myers-move-measure-proof.bend as M
import ../lemmas/perfect.bend as P

def impossible(+n: Nat,e: {1n+n == 0n : Nat}) -> Empty:
  P.ft(Equal.cong(Nat,Bool,NatCase.is_positive,0n,1n+n,Equal.sym(Nat,1n+n,0n,e)))

def cancel(+n: Nat,+k: Nat,e: {1n+n == 1n+k : Nat}) -> {n == k : Nat}:
  Equal.cong(Nat,Nat,NatCase.pred,1n+n,1n+k,e)

def drain(+ms: M.Moves(),+a: C.Chars(),+b: C.Chars()) -> Data:
  {I.price(T.walk(Char,ms,a,b)) == M.count(M.price(),ms) : Nat}

def empty_old(a: C.Chars(),+b: C.Chars(),la: {0n == W.width(a) : Nat}) -> {I.price(T.walk.rest(Char,a,b)) == I.price(T.walk.ins(Char,b)) : Nat}:
  match a:
    case Nil{}: {==}
    case Con{_,xs}: Empty.absurd({I.price(T.walk.rest(Char,a,b)) == I.price(T.walk.ins(Char,b)) : Nat},impossible(W.width(xs),Equal.sym(Nat,0n,1n+W.width(xs),la)))

def empty_new(b: C.Chars(),lb: {0n == W.width(b) : Nat}) -> {I.price(T.walk.ins(Char,b)) == 0n : Nat}:
  match b:
    case Nil{}: {==}
    case Con{_,ys}: Empty.absurd({I.price(T.walk.ins(Char,b)) == 0n : Nat},impossible(W.width(ys),Equal.sym(Nat,0n,1n+W.width(ys),lb)))

def walk(ms: M.Moves(),a: C.Chars(),b: C.Chars(),la: {M.count(M.old(),ms) == W.width(a) : Nat},lb: {M.count(M.new(),ms) == W.width(b) : Nat}) -> drain(ms,a,b):
  match ms a b:
    case Nil{} +u +v:
      Equal.trans(Nat,I.price(T.walk.rest(Char,u,v)),I.price(T.walk.ins(Char,v)),0n,empty_old(u,v,la),empty_new(v,lb))
    case Con{T.MSame{},+t} Con{+x,+xs} Con{+y,+ys}:
      walk(t,xs,ys,cancel(M.count(M.old(),t),W.width(xs),la),cancel(M.count(M.new(),t),W.width(ys),lb))
    case Con{T.MSame{},+t} Nil{} +v:
      Empty.absurd(drain(T.MSame{} <> t,Nil{},v),impossible(M.count(M.old(),t),la))
    case Con{T.MSame{},+t} Con{+x,+xs} Nil{}:
      Empty.absurd(drain(T.MSame{} <> t,x <> xs,Nil{}),impossible(M.count(M.new(),t),lb))
    case Con{T.MDel{},+t} Con{_,+xs} +v:
      Equal.cong(Nat,Nat,k => 1n+k,I.price(T.walk(Char,t,xs,v)),M.count(M.price(),t),walk(t,xs,v,cancel(M.count(M.old(),t),W.width(xs),la),lb))
    case Con{T.MDel{},+t} Nil{} +v:
      Empty.absurd(drain(T.MDel{} <> t,Nil{},v),impossible(M.count(M.old(),t),la))
    case Con{T.MIns{},+t} +u Con{_,+ys}:
      Equal.cong(Nat,Nat,k => 1n+k,I.price(T.walk(Char,t,u,ys)),M.count(M.price(),t),walk(t,u,ys,la,cancel(M.count(M.new(),t),W.width(ys),lb)))
    case Con{T.MIns{},+t} +u Nil{}:
      Empty.absurd(drain(T.MIns{} <> t,u,Nil{}),impossible(M.count(M.new(),t),lb))

def canon_walk(+ms: M.Moves(),+a: C.Chars(),+b: C.Chars(),la: {M.count(M.old(),ms) == W.width(a) : Nat},lb: {M.count(M.new(),ms) == W.width(b) : Nat}) ->
  {I.price(T.walk(Char,T.canon(ms,0n,0n),a,b)) == M.count(M.price(),ms) : Nat}:
  +cs = T.canon(ms,0n,0n)
  Equal.trans(Nat,I.price(T.walk(Char,cs,a,b)),M.count(M.price(),cs),M.count(M.price(),ms),
    walk(cs,a,b,
      Equal.trans(Nat,M.count(M.old(),cs),M.count(M.old(),ms),W.width(a),M.canon(M.old(),ms,0n,0n),la),
      Equal.trans(Nat,M.count(M.new(),cs),M.count(M.new(),ms),W.width(b),M.canon(M.new(),ms,0n,0n),lb)),
    M.canon(M.price(),ms,0n,0n))
