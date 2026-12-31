import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./heap-inventory-proof.bend as I
import ./heap-order-proof.bend as O
import ./vec-list-model.bend as M
import ./aheap.bend as A
import ./aheap-array-proof.bend as B
import ./aheap-slots-proof.bend as S

def Lower(~T: Data, ~le: T -> T -> Bool, lo: Maybe<&2, T>, x: T) -> Data:
  match lo:
    case None{}:
      Unit
    case Some{y}:
      {le(y, x) == True{} : Bool}

def Edge(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2, T>, i: Nat) -> Data:
  match i:
    case 0n:
      Unit
    case 1n:
      Unit
    case 2n+ +k:
      {le(M.at(T, s, xs, Nat.div(2n+k, 2n)), M.at(T, s, xs, 2n+k)) == True{} : Bool}

def Order(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2, T>, n: Nat) -> Data:
  S.All(~(i => Edge(~T, ~le, s, xs, i)), n)

def Root(~T: Data, ~le: T -> T -> Bool, +s: T, +xs: List<&2, T>, n: Nat, lo: Maybe<&2, T>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Lower(~T, ~le, lo, M.at(T, s, xs, 1n))

def Valid(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, +n: Nat, +m: Nat, +lo: Maybe<&2, T>, +s: T, +xs: List<&2, T>) -> Data:
  I.Both<Order(~T, ~le, s, xs, n), I.Both<Root(~T, ~le, s, xs, n, lo), {S.mass(~T, ~w, s, xs, n) == m : Nat}>>

type Repr<-T: Data, -h: A.AHeap<T>, -n: Nat, -m: Nat, -P: T -> List<&2, T> -> Data> is Data:
  Blank{empty: {h == A.AHNil{} : A.AHeap<T>}, zero: {n == 0n : Nat}, none: {m == 0n : Nat}}
  Packed{d: Nat, s: T, xs: List<&2, T>, depth: N.lt(d, 32n), fit: N.lt(n, L.pow2(d)), slots: B.Sized(T, d, xs),
    heap: {h == A.AHeap{n, d, L.pow2(d), s, M.build(T, d, s, xs)} : A.AHeap<T>}, valid: P(s, xs)}

def State(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, -h: A.AHeap<T>, +n: Nat, +m: Nat, +lo: Maybe<&2, T>) -> Data:
  Repr<T, h, n, m, (s => xs => Valid(~T, ~le, ~w, n, m, lo, s, xs))>

def Popped(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat, r: A.AHeap<T> & Maybe<&2, T>, n: Nat, +m: Nat, +lo: Maybe<&2, T>) -> Data:
  (h, value) = r
  match value:
    case None{}:
      I.Both<{n == 0n : Nat}, State(~T, ~le, ~w, h, n, m, lo)>
    case Some{+x}:
      I.Both<N.lt(0n, n), I.Both<Lower(~T, ~le, lo, x), I.Both<{m == Nat.add(w(x), Nat.sub(m, w(x))) : Nat},
        State(~T, ~le, ~w, h, Nat.sub(n, 1n), Nat.sub(m, w(x)), Some{x})>>>

def Push(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat) -> Type:
  @-h: A.AHeap<T> -> @+n: Nat -> @+m: Nat -> @+lo: Maybe<&2, T> -> @+x: T ->
  State(~T, ~le, ~w, h, n, m, lo) -> N.lt(1n+n, L.pow2(31n)) ->
  State(~T, ~le, ~w, A.push(~T, ~le, h, x), 1n+n, Nat.add(w(x), m), None{})

def Pop(~T: Data, ~le: T -> T -> Bool, ~w: T -> Nat) -> Type:
  @-h: A.AHeap<T> -> @+n: Nat -> @+m: Nat -> @+lo: Maybe<&2, T> -> State(~T, ~le, ~w, h, n, m, lo) ->
  Popped(~T, ~le, ~w, A.pop(~T, ~le, h), n, m, lo)
