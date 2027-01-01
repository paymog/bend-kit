import Base
import ./codec.bend as C
import ./cursor-proof.bend as K
import ./feed-proof.bend as F
import ../lemmas/array.bend as T

type Action is Data:
  Feed{len: U32,tree: T.Tree<U32>}
  Pull{}

def Actions() -> Data: List<&2,Action>

type Trace is Type:
  Limit{}
  Incomplete{}
  Malformed{}
  Decoded{m: C.Back,tail: Trace}

def drained(m: C.Next,r: C.Reader,again: C.Reader -> Trace) -> Trace:
  match m:
    case C.Got{x}: Decoded{x,again(r)}
    case C.Want{}: Incomplete{}
    case C.Bad{}: Malformed{}

def drain_step(pair: C.Reader & C.Next,again: C.Reader -> Trace) -> Trace:
  (r,m) = pair
  drained(m,r,again)

def drain(fuel: Nat,r: C.Reader) -> Trace:
  match fuel:
    case 0n: Limit{}
    case 1n+left: drain_step(C.next(r),q => drain(left,q))

def pulled(m: C.Next,r: C.Reader,+fuel: Nat,again: Nat -> C.Reader -> Trace) -> Trace:
  match m:
    case C.Got{x}: Decoded{x,again(fuel,r)}
    case C.Want{}: again(1n+fuel,r)
    case C.Bad{}: Malformed{}

def pull(pair: C.Reader & C.Next,+fuel: Nat,again: Nat -> C.Reader -> Trace) -> Trace:
  (r,m) = pair
  pulled(m,r,fuel,again)

def run(actions: Actions(),+fuel: Nat,r: C.Reader) -> Trace:
  match actions fuel:
    case Nil{} _: drain(fuel,r)
    case Con{Feed{n,t},rest} _: run(rest,fuel,C.feed(r,K.bytes(n,t)))
    case Con{Pull{},_} 0n: Limit{}
    case Con{Pull{},rest} 1n+f: pull(C.next(r),f,k => q => run(rest,k,q))

def future(actions: Actions()) -> String:
  match actions:
    case Nil{}: SNil{}
    case Con{Feed{n,t},rest}: F.octets(n,t) ++ future(rest)
    case Con{Pull{},rest}: future(rest)