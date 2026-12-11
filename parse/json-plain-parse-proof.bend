import Base
import ./parse.bend as P
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-string-run-proof.bend as Run
import ./json-string-wrapper-proof.bend as Wrapper
import ./json-string-driver-proof.bend as Driver
import ../bytes/append-proof.bend as Packed
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


def remaining(p: String,+o: U32,+fuel: Nat) ->
    {Token.advance(p,SNil{},o,fuel) == P.Cur{SNil{},P.off(Token.advance(p,SNil{},o,fuel)),P.fuel(Token.advance(p,SNil{},o,fuel))} : P.Cur}:
  match p:
    case SNil{}: {==}
    case SCon{c,t}: remaining(t,U32.add(o,1),P.dec(fuel))

def positive(p: String,+o: U32,+fuel: Nat,
    step: Run.steps(p,o),old: N.lt(0n,U32.to_nat(o))) -> N.lt(0n,U32.to_nat(P.off(Token.advance(p,SNil{},o,fuel)))):
  match p:
    case SNil{}: old
    case SCon{c,t}:
      (inc,rest) = step
      +j = U32.add(o,1)
      +near : N.lt(U32.to_nat(o),U32.to_nat(j)) = (%L.u32_is_lt_nat(o,j) : {_ == True{} : Bool}; inc)
      positive(t,j,P.dec(fuel),rest,N.lt_trans(0n,U32.to_nat(o),U32.to_nat(j),old,near))

def prepend(+c: Char,+t: String,+o: U32,+n: Nat,inc: {U32.is_lt(o,U32.add(o,1)) == True{} : Bool},
    bundle: Run.steps(t,U32.add(o,1)) &
      N.lt(0n,U32.to_nat(P.off(Token.advance(t ++ "\"",SNil{},U32.add(o,1),P.dec(n)))))) ->
    Run.steps(SCon{c,t},o) & N.lt(0n,U32.to_nat(P.off(Token.advance(SCon{c,t} ++ "\"",SNil{},o,n)))):
  (more,nonzero) = bundle
  ((inc,more),nonzero)

def stepped(p: String,+o: U32,+n: Nat,steps: Run.steps(p ++ "\"",o),old: N.lt(0n,U32.to_nat(o))) ->
    Run.steps(p,o) & N.lt(0n,U32.to_nat(P.off(Token.advance(p ++ "\"",SNil{},o,n)))):
  match p:
    case SNil{}: (Unit{},positive("\"",o,n,steps,old))
    case SCon{+c,+t}:
      (+inc,more) = steps
      +j = U32.add(o,1)
      +near : N.lt(U32.to_nat(o),U32.to_nat(j)) = (%L.u32_is_lt_nat(o,j) : {_ == True{} : Bool}; inc)
      prepend(c,t,o,n,inc,stepped(t,j,P.dec(n),more,N.lt_trans(0n,U32.to_nat(o),U32.to_nat(j),old,near)))

def plain_at(+p: String,allowed: Token.All(~J.is_plain,p),
    bundle: Run.steps(p,1) &
      N.lt(0n,U32.to_nat(P.off(Token.advance(p ++ "\"",SNil{},1,Nat.add(String.length(p),1n)))))) ->
    {J.parse(SCon{Chr{34},p ++ "\""}) == Some{J.Str{p}} : Maybe<&2,J.Val>}:
  (steps,nonzero) = bundle
  +rest = p ++ "\""
  +k = String.length(p)
  +n = Nat.add(k,1n)
  +len : {String.length(rest) == n : Nat} = Packed.length_append(p,"\"")
  +end = Token.advance(rest,SNil{},1,n)
  +at = P.off(end)
  +fuel = P.fuel(end)
  +source : P.Cur = P.Cur{SCon{Chr{34},rest},0,1n+String.length(rest)}
  +token : {J.str(source) == P.Ok{p,P.Cur{SNil{},at,fuel}} : P.Res<String>} = (
    %Equal.sym(Nat,String.length(rest),n,len) : {J.str(P.Cur{SCon{Chr{34},rest},0,1n+_}) == P.Ok{p,P.Cur{SNil{},at,fuel}} : P.Res<String>}
    %remaining(rest,1,n) : {J.str(P.Cur{SCon{Chr{34},rest},0,1n+n}) == P.Ok{p,_} : P.Res<String>}
    Wrapper.plain(p,SNil{},0,1n,allowed,steps))
  +at_ok : {U32.is_lt(0,at) == True{} : Bool} = (
    %Equal.sym(Bool,U32.is_lt(0,at),Nat.is_lt(0n,U32.to_nat(at)),L.u32_is_lt_nat(0,at)) : {_ == True{} : Bool}
    nonzero)
  Driver.top(rest,p,at,fuel,token,at_ok)

def plain(+p: String,allowed: Token.All(~J.is_plain,p),steps: Run.steps(p ++ "\"",1)) ->
    {J.parse(SCon{Chr{34},p ++ "\""}) == Some{J.Str{p}} : Maybe<&2,J.Val>}:
  plain_at(p,allowed,stepped(p,1,Nat.add(String.length(p),1n),steps,{==}))
