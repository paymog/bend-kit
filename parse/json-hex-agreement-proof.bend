import Base
import ./json.bend as J
import ./json-token-proof.bend as Token
import ./json-hex-proof.bend as Hex
import bend-kit-json@0.7.3.3/json.bend as Ref

def impossible(b: Bool) -> Type:
  match b:
    case False{}: Unit
    case True{}: Empty

def false_true(h: {False{} == True{} : Bool}) -> Empty:
  %h : impossible(_)
  Unit{}

def accepted_digit(d: Bool,lo: Bool,hi: Bool,+c: U32,ok: {Bool.or(d,Bool.or(lo,hi)) == True{} : Bool}) ->
    {Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,lo,U32.sub(c,87),Bool.pick(U32,hi,U32.sub(c,55),99))) ==
      Bool.pick(U32,d,U32.sub(c,48),Bool.pick(U32,lo,U32.sub(c,87),U32.sub(c,55))) : U32}:
  match d lo hi:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}:
      Empty.absurd({99 == U32.sub(c,55) : U32},false_true(ok))

def digit(+c: U32,h: {J.is_hex(c) == True{} : Bool}) -> {Ref.hexd(c) == J.hexd(c) : U32}:
  accepted_digit(J.is_digit(c),Bool.and(U32.is_le(97,c),U32.is_le(c,102)),Bool.and(U32.is_le(65,c),U32.is_le(c,70)),c,h)

def reference(s: String,+acc: U32) -> U32:
  match s:
    case SNil{}: acc
    case SCon{Chr{+c},t}: reference(t,U32.add(U32.mul(acc,16),Ref.hexd(c)))

def fold(s: String,+acc: U32,accepted: Token.All(~J.is_hex,s)) -> {reference(s,acc) == J.hex.val(s,acc) : U32}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c},+t}:
      (ok,rest) = accepted
      +old = U32.mul(acc,16)
      %digit(c,ok) : {reference(t,U32.add(old,Ref.hexd(c))) == J.hex.val(t,U32.add(old,_)) : U32}
      fold(t,U32.add(old,Ref.hexd(c)),rest)

def count4(+a: U32,+b: U32,+c: U32,+d: U32,
    ha: {J.is_hex(a) == True{} : Bool},hb: {J.is_hex(b) == True{} : Bool},hc: {J.is_hex(c) == True{} : Bool},hd: {J.is_hex(d) == True{} : Bool}) ->
    {reference(Hex.four(a,b,c,d),0) == J.hex.val(Hex.four(a,b,c,d),0) : U32}:
  fold(Hex.four(a,b,c,d),0,(ha,hb,hc,hd,Unit{}))
