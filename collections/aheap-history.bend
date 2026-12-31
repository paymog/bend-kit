import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./aheap.bend as A
import ./aheap-model.bend as H

# Some pushes, None pops. The newest operation is at the head.
def count(-T: Data, ops: List<&2,Maybe<&2,T>>) -> Nat:
  match ops:
    case Nil{}:
      0n
    case Con{Some{x},t}:
      1n+count(T,t)
    case Con{None{},t}:
      Nat.sub(count(T,t),1n)

def Fits(-T: Data, ops: List<&2,Maybe<&2,T>>) -> Data:
  match ops:
    case Nil{}:
      Unit
    case Con{Some{x},+t}:
      I.Both<N.lt(1n+count(T,t),L.pow2(31n)),Fits(T,t)>
    case Con{None{},t}:
      Fits(T,t)

def pushed(~T: Data, ~w: T -> Nat, ops: List<&2,Maybe<&2,T>>) -> Nat:
  match ops:
    case Nil{}:
      0n
    case Con{Some{x},t}:
      Nat.add(w(x),pushed(~T,~w,t))
    case Con{None{},t}:
      pushed(~T,~w,t)

def record(~T: Data, ~w: T -> Nat, out: Nat, r: A.AHeap<T> & Maybe<&2,T>) -> A.AHeap<T> & Nat:
  (h,v) = r
  match v:
    case None{}:
      (h,out)
    case Some{x}:
      (h,Nat.add(w(x),out))

def step(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, op: Maybe<&2,T>, r: A.AHeap<T> & Nat) -> A.AHeap<T> & Nat:
  match op:
    case Some{x}:
      (h,out) = r
      (A.push(~T,~le,h,x),out)
    case None{}:
      (h,out) = r
      record(~T,~w,out,A.pop(~T,~le,h))

def run(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, ops: List<&2,Maybe<&2,T>>) -> A.AHeap<T> & Nat:
  match ops:
    case Nil{}:
      (A.new(~T),0n)
    case Con{op,t}:
      step(~T,~le,~w,op,run(~T,~le,~w,t))

type Account<-out: Nat, -total: Nat, -P: Nat -> Data> is Data:
  Account{remaining: Nat, state: P(remaining), sum: {Nat.add(out,remaining) == total : Nat}}

def Invariant(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, r: A.AHeap<T> & Nat, n: Nat, total: Nat) -> Data:
  (h,out) = r
  Account<out,total,(m=>H.State(~T,~le,~w,h,n,m,None{}))>

def finish(~T: Data, ~le: T -> T -> Bool, r: A.AHeap<T> & Nat) -> List<&2,T> & Nat:
  (h,out) = r
  (A.to_list(~T,~le,h),out)
