import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-string-run-proof.bend as Run
import ./json-string-driver-proof.bend as Driver
import ./json-mixed-string-proof.bend as Mixed
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def steps(s: String,+o: U32,+limit: Nat,+fits: N.le(limit,L.pow2(32n)),
    +bound: N.lt(Nat.add(String.length(s),U32.to_nat(o)),limit)) -> Run.steps(s,o):
  match s:
    case SNil{}: Unit{}
    case SCon{ch,+t}:
      +j = U32.add(o,1)
      +x = U32.to_nat(o)
      +k = String.length(t)
      +near = N.lt_of_le_of_lt(1n+x,1n+Nat.add(k,x),limit,Packed.le_add_left(x,k),bound)
      +e = Packed.add_one_nat(o,N.lt_of_lt_of_le(1n+x,limit,L.pow2(32n),near,fits))
      +next : N.lt(Nat.add(k,U32.to_nat(j)),limit) = (
        %Equal.sym(Nat,U32.to_nat(j),1n+x,e) : N.lt(Nat.add(k,_),limit)
        %Equal.sym(Nat,Nat.add(k,1n+x),1n+Nat.add(k,x),N.add_succ(k,x)) : N.lt(_,limit)
        bound)
      +move : {U32.is_lt(o,j) == True{} : Bool} = (
        %Equal.sym(Bool,U32.is_lt(o,j),Nat.is_lt(x,U32.to_nat(j)),L.u32_is_lt_nat(o,j)) : {_ == True{} : Bool}
        %Equal.sym(Nat,U32.to_nat(j),1n+x,e) : {Nat.is_lt(x,_) == True{} : Bool}
        N.lt_succ_self(x))
      (move,steps(t,j,limit,fits,next))

def lt(+x: U32,+y: U32,h: {U32.is_lt(x,y) == True{} : Bool}) -> N.lt(U32.to_nat(x),U32.to_nat(y)):
  %L.u32_is_lt_nat(x,y) : {_ == True{} : Bool}
  h

def lt_word(+x: U32,+y: U32,h: N.lt(U32.to_nat(x),U32.to_nat(y))) -> {U32.is_lt(x,y) == True{} : Bool}:
  %Equal.sym(Bool,U32.is_lt(x,y),Nat.is_lt(U32.to_nat(x),U32.to_nat(y)),L.u32_is_lt_nat(x,y)) : {_ == True{} : Bool}
  h

def valid(ps: List<&2,Mixed.Piece>) -> Type:
  match ps:
    case Nil{}: Unit
    case Con{p,more}: Mixed.valid(p) & valid(more)

def put(+p: Mixed.Piece,+ps: List<&2,Mixed.Piece>,+o: U32,+n: Nat,h: Mixed.valid(p),
    inc: {U32.is_lt(o,Mixed.offset(p,o)) == True{} : Bool},
    rest: Mixed.evidence(ps,Mixed.offset(p,o)) & N.lt(0n,U32.to_nat(P.off(Mixed.closing(ps,SNil{},Mixed.offset(p,o),Mixed.dec(p,n)))))) ->
    Mixed.evidence(Con{p,ps},o) & N.lt(0n,U32.to_nat(P.off(Mixed.closing(Con{p,ps},SNil{},o,n)))):
  (ready,positive) = rest
  ((h,inc,ready),positive)

def ready(ps: List<&2,Mixed.Piece>,+o: U32,+n: Nat,vs: valid(ps),hs: Run.steps(Mixed.spelling(ps,"\""),o)) ->
    Mixed.evidence(ps,o) & N.lt(0n,U32.to_nat(P.off(Mixed.closing(ps,SNil{},o,n)))):
  match ps:
    case Nil{}:
      (inc,done) = hs
      +x = U32.to_nat(o)
      +j = U32.add(o,1)
      (Unit{},N.lt_of_le_of_lt(0n,x,U32.to_nat(j),N.zero_le(x),lt(o,j,inc)))
    case Con{Mixed.RawChar{+c},+more}:
      (v,rest) = vs
      (inc,next) = hs
      +j = U32.add(o,1)
      put(Mixed.RawChar{c},more,o,n,v,inc,ready(more,j,P.dec(n),rest,next))
    case Con{Mixed.ShortEscape{+c},+more}:
      (v,rest) = vs
      (inc,after_one) = hs
      (inc2,next) = after_one
      +j = U32.add(o,1)
      +k = U32.add(j,1)
      +both = lt_word(o,k,N.lt_trans(U32.to_nat(o),U32.to_nat(j),U32.to_nat(k),lt(o,j,inc),lt(j,k,inc2)))
      put(Mixed.ShortEscape{c},more,o,n,v,both,ready(more,k,P.dec(P.dec(n)),rest,next))

def empty_tail(ps: List<&2,Mixed.Piece>,+o: U32,+n: Nat) ->
    {Mixed.closing(ps,SNil{},o,n) == P.Cur{SNil{},P.off(Mixed.closing(ps,SNil{},o,n)),P.fuel(Mixed.closing(ps,SNil{},o,n))} : P.Cur}:
  match ps:
    case Nil{}: {==}
    case Con{+p,more}: empty_tail(more,Mixed.offset(p,o),Mixed.dec(p,n))

def top_at(+ps: List<&2,Mixed.Piece>,
    bundle: Mixed.evidence(ps,1) & N.lt(0n,U32.to_nat(P.off(Mixed.closing(ps,SNil{},1,String.length(Mixed.spelling(ps,"\""))))))) ->
    {J.parse(SCon{Chr{34},Mixed.spelling(ps,"\"" )}) == Some{J.Str{J.chars(Mixed.codes(ps))}} : Maybe<&2,J.Val>}:
  (good,positive) = bundle
  +s = Mixed.spelling(ps,"\"")
  +n = String.length(s)
  +end = Mixed.closing(ps,SNil{},1,n)
  +at = P.off(end)
  +fuel = P.fuel(end)
  +v = J.chars(Mixed.codes(ps))
  +token : {J.str(P.Cur{SCon{Chr{34},s},0,1n+n}) == P.Ok{v,P.Cur{SNil{},at,fuel}} : P.Res<String>} = (
    %empty_tail(ps,1,n) : {J.str(P.Cur{SCon{Chr{34},s},0,1n+n}) == P.Ok{v,_} : P.Res<String>}
    Mixed.string(ps,SNil{},0,good))
  Driver.top(s,v,at,fuel,token,lt_word(0,at,positive))

def top_bounded(+ps: List<&2,Mixed.Piece>,+cap: Nat,fit: N.le(cap,L.pow2(32n)),vs: valid(ps),
    bound: N.lt(1n+String.length(Mixed.spelling(ps,"\"")),cap)) ->
    {J.parse(SCon{Chr{34},Mixed.spelling(ps,"\"")}) == Some{J.Str{J.chars(Mixed.codes(ps))}} : Maybe<&2,J.Val>}:
  +s = Mixed.spelling(ps,"\"")
  +n = String.length(s)
  +room : N.lt(Nat.add(n,1n),cap) = (
    %Equal.sym(Nat,Nat.add(n,1n),1n+Nat.add(n,0n),N.add_succ(n,0n)) : N.lt(_,cap)
    %Equal.sym(Nat,Nat.add(n,0n),n,N.add_zero(n)) : N.lt(1n+_,cap)
    bound)
  top_at(ps,ready(ps,1,n,vs,steps(s,1,cap,fit,room)))

def top(+ps: List<&2,Mixed.Piece>,vs: valid(ps),bound: N.lt(1n+String.length(Mixed.spelling(ps,"\"")),L.pow2(32n))) ->
    {J.parse(SCon{Chr{34},Mixed.spelling(ps,"\"")}) == Some{J.Str{J.chars(Mixed.codes(ps))}} : Maybe<&2,J.Val>}:
  top_bounded(ps,L.pow2(32n),N.le_refl(L.pow2(32n)),vs,bound)
