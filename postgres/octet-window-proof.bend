import Base
import ./cursor-proof.bend as K
import ./encode-lanes-proof.bend as E
import ./feed-proof.bend as F
import ./window-proof.bend as W
import ../bytes/append-proof.bend as P
import ../bytes/lane-proof.bend as Lane
import ../bytes/bytes.bend as Local
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def Octets(+s: String) -> Data:
  match s:
    case SNil{}: Unit
    case SCon{Chr{c},t}: +Sigma<{B.b8(c) == c : U32},_ => Octets(t)>

def peek(+t: T.Tree<U32>,+i: U32) -> {B.b8(P.peek(t,i)) == P.peek(t,i) : U32}:
  Lane.b8_idem(U32.shrn(T.read(U32,t,U32.shrn(i,2n)),Local.shift(i)))

def traced(n: Nat,+t: T.Tree<U32>,+i: U32,+a: String,tail: Octets(a)) -> Octets(E.trace(n,t,i,a,P.peek(t,i))):
  match n:
    case 0n: tail
    case 1n+p: traced(p,t,U32.sub(i,1),SCon{Chr{P.peek(t,i)},a},(peek(t,i),tail))

def whole(+l: U32,+t: T.Tree<U32>) -> Octets(F.octets(l,t)):
  %Equal.sym(String,F.octets(l,t),E.trace(U32.to_nat(l),t,U32.sub(l,1),SNil{},P.peek(t,U32.sub(l,1))),E.octets(l,t)) : Octets(_)
  traced(U32.to_nat(l),t,U32.sub(l,1),SNil{},Unit{})

def drop(n: Nat,+s: String,all: Octets(s)) -> Octets(String.drop(s,n)):
  match n:
    case 0n:
      match s:
        case SNil{}: all
        case SCon{_,_}: all
    case 1n+p:
      match s:
        case SNil{}: Unit{}
        case SCon{Chr{_},+t}:
          (_,tail) = all
          drop(p,t,tail)

def take(n: Nat,+s: String,all: Octets(s)) -> Octets(String.take(s,n)):
  match n:
    case 0n:
      match s:
        case SNil{}: Unit{}
        case SCon{_,_}: Unit{}
    case 1n+p:
      match s:
        case SNil{}: Unit{}
        case SCon{Chr{_},+t}:
          (head,tail) = all
          (head,take(p,t,tail))

def window(+l: U32,+t: T.Tree<U32>,+i: U32,+e: U32,+s: String,span: K.Span<l,t,i,e,s>) -> Octets(s):
  K.Span{_,_,view} = span
  %view : Octets(_)
  take(String.length(s),String.drop(F.octets(l,t),U32.to_nat(i)),drop(U32.to_nat(i),F.octets(l,t),whole(l,t)))