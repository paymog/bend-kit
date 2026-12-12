import Base
import ./myers-clip-proof.bend as C
import ./myers-match-proof.bend as M
import ../collections/vec-list-model.bend as V
import ../lemmas/perfect.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def width(+xs: C.Chars()) -> Nat: List.length(&2,Char,xs)

def missing(n: Nat,xs: C.Chars(),h: {Nat.is_lt(n,width(xs)) == False{} : Bool}) -> {M.drop(xs,n) == Nil{} : C.Chars()}:
  match n xs:
    case 0n Nil{}: {==}
    case 1n+p Nil{}: {==}
    case 0n Con{x,t}: Empty.absurd({M.drop(x <> t,0n) == Nil{} : C.Chars()},P.ft(Equal.sym(Bool,True{},False{},h)))
    case 1n+p Con{_,t}: missing(p,t,h)

type Read<-xs: C.Chars(),-n: Nat,-seed: Char> is Data:
  Read{tail: C.Chars(), exact: {M.drop(xs,n) == V.at(Char,seed,xs,n) <> tail : C.Chars()}}

def read_next(+x: Char,+t: C.Chars(),+n: Nat,+seed: Char,r: Read<t,n,seed>) -> Read<x <> t,1n+n,seed>:
  Read{tail,exact} = r
  Read{tail,exact}

def read(n: Nat,xs: C.Chars(),+seed: Char,fit: N.lt(n,width(xs))) -> Read<xs,n,seed>:
  match n xs:
    case 0n Nil{}: Empty.absurd(Read<Nil{},0n,seed>,P.ft(fit))
    case 1n+p Nil{}: Empty.absurd(Read<Nil{},1n+p,seed>,P.ft(fit))
    case 0n Con{x,t}: Read{t,{==}}
    case 1n+ +p Con{+x,+t}: read_next(x,t,p,seed,read(p,t,seed,fit))

def heads(+a: C.Chars(),+b: C.Chars(),+n: Nat,+m: Nat,+seed: Char,ra: Read<a,n,seed>,rb: Read<b,m,seed>) ->
  {M.pair(M.drop(a,n),M.drop(b,m)) == Char.is_eq(V.at(Char,seed,a,n),V.at(Char,seed,b,m)) : Bool}:
  Read{+at,ea} = ra
  Read{+bt,eb} = rb
  %Equal.sym(C.Chars(),M.drop(a,n),V.at(Char,seed,a,n) <> at,ea) : {M.pair(_,M.drop(b,m)) == Char.is_eq(V.at(Char,seed,a,n),V.at(Char,seed,b,m)) : Bool}
  %Equal.sym(C.Chars(),M.drop(b,m),V.at(Char,seed,b,m) <> bt,eb) : {M.pair(V.at(Char,seed,a,n) <> at,_) == Char.is_eq(V.at(Char,seed,a,n),V.at(Char,seed,b,m)) : Bool}
  {==}

def right_miss(xs: C.Chars()) -> {M.pair(xs,Nil{}) == False{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{_,_}: {==}

def indices(aok: Bool,bok: Bool,+a: C.Chars(),+b: C.Chars(),+n: Nat,+m: Nat,+seed: Char,
  ha: {Nat.is_lt(n,width(a)) == aok : Bool},hb: {Nat.is_lt(m,width(b)) == bok : Bool}) ->
  {M.pair(M.drop(a,n),M.drop(b,m)) == Bool.and(Bool.and(aok,bok),Char.is_eq(V.at(Char,seed,a,n),V.at(Char,seed,b,m))) : Bool}:
  match aok bok:
    case False{} _:
      %Equal.sym(C.Chars(),M.drop(a,n),Nil{},missing(n,a,ha)) : {M.pair(_,M.drop(b,m)) == False{} : Bool}
      {==}
    case True{} False{}:
      %Equal.sym(C.Chars(),M.drop(b,m),Nil{},missing(m,b,hb)) : {M.pair(M.drop(a,n),_) == False{} : Bool}
      right_miss(M.drop(a,n))
    case True{} True{}: heads(a,b,n,m,seed,read(n,a,seed,ha),read(m,b,seed,hb))

def probe(+a: C.Chars(),+b: C.Chars(),+d: Nat,+i: Nat,+p: Nat,+seed: Char) ->
  {M.test(a,b,d,i,p) == Bool.and(Bool.and(Nat.is_lt(Nat.add(d,p),width(a)),Nat.is_lt(Nat.add(i,p),width(b))),
    Char.is_eq(V.at(Char,seed,a,Nat.add(d,p)),V.at(Char,seed,b,Nat.add(i,p)))) : Bool}:
  +n = Nat.add(d,p)
  +m = Nat.add(i,p)
  indices(Nat.is_lt(n,width(a)),Nat.is_lt(m,width(b)),a,b,n,m,seed,{==},{==})
