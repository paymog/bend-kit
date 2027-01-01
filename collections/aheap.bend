# A binary min-heap in one owned array. Slot zero is unused.
import Base

type AHeap<-T: Data> is Type:
  AHNil{}
  AHeap{len: Nat, depth: Nat, cap: Nat, seed: T, buf: Array<T>}

def get(~T: Data, a: Array<T>, i: Nat) -> Array<T> & T:
  Array.get(T, a, U32.from_nat(i))

def put(~T: Data, a: Array<T>, i: Nat, x: T) -> Array<T>:
  Array.set(T, a, U32.from_nat(i), x)

def up.look(~T: Data, ~le: T -> T -> Bool, +i: Nat, +x: T, r: Array<T> & T) -> Array<T> & Nat & T & Bool:
  (a, +y) = r
  (a, i, y, Bool.or(Nat.is_eq(i, 1n), le(y, x)))

def up.at(~T: Data, ~le: T -> T -> Bool, +x: T, a: Array<T>, +i: Nat) -> Array<T> & Nat & T & Bool:
  up.look(~T, ~le, i, x, get(~T, a, Nat.div(i, 2n)))

def up(~T: Data, ~le: T -> T -> Bool, fuel: Nat, s: Array<T> & Nat & T & Bool, +x: T) -> Array<T>:
  match fuel:
    case 0n:
      (a, i, y, stop) = s
      put(~T, a, i, x)
    case 1n+p:
      (a, +i, y, stop) = s
      match stop:
        case True{}:
          put(~T, a, i, x)
        case False{}:
          up(~T, ~le, p, up.at(~T, ~le, x, put(~T, a, i, y), Nat.div(i, 2n)), x)

def rise(~T: Data, ~le: T -> T -> Bool, a: Array<T>, +i: Nat, +x: T) -> Array<T>:
  up(~T, ~le, i, up.at(~T, ~le, x, a, i), x)

def new(~T: Data) -> AHeap<T>:
  AHNil{}

def push.if(~T: Data, ~le: T -> T -> Bool, full: Bool, +n: Nat, +x: T, buf: Array<T>, +d: Nat, +cap: Nat, +seed: T) -> AHeap<T>:
  match full:
    case False{}:
      AHeap{n, d, cap, seed, rise(~T, ~le, buf, n, x)}
    case True{}:
      AHeap{n, 1n+d, Nat.double(cap), seed, rise(~T, ~le, ANode{buf, Array.new(T, d, seed)}, n, x)}

def push(~T: Data, ~le: T -> T -> Bool, h: AHeap<T>, +x: T) -> AHeap<T>:
  match h:
    case AHNil{}:
      AHeap{1n, 1n, 2n, x, ANode{ALeaf{x}, ALeaf{x}}}
    case AHeap{+n, d, +cap, seed, buf}:
      push.if(~T, ~le, Nat.is_eq(1n+n, cap), 1n+n, x, buf, d, cap, seed)

def size(~T: Data, h: AHeap<T>) -> AHeap<T> & Nat:
  match h:
    case AHNil{}:
      (AHNil{}, 0n)
    case AHeap{+n, d, cap, seed, buf}:
      (AHeap{n, d, cap, seed, buf}, n)

def peek.fin(~T: Data, n: Nat, d: Nat, cap: Nat, seed: T, r: Array<T> & T) -> AHeap<T> & Maybe<&2, T>:
  (a, x) = r
  (AHeap{n, d, cap, seed, a}, Some{x})

def peek(~T: Data, h: AHeap<T>) -> AHeap<T> & Maybe<&2, T>:
  match h:
    case AHNil{}:
      (AHNil{}, None{})
    case AHeap{0n, d, cap, seed, a}:
      (AHeap{0n, d, cap, seed, a}, None{})
    case AHeap{1n+n, d, cap, seed, a}:
      peek.fin(~T, 1n+n, d, cap, seed, get(~T, a, 1n))

# A missing right child is the slot that held the last key.
def down.right(~T: Data, ~le: T -> T -> Bool, +k: Nat, +x: T, +l: T, r: Array<T> & T) -> Array<T> & Nat & T & Bool:
  (a, +v) = r
  +left = le(l, v)
  +y = Bool.pick(T, left, l, v)
  (a, Bool.pick(Nat, left, k, 1n+k), y, le(x, y))

def down.left(~T: Data, ~le: T -> T -> Bool, +k: Nat, x: T, r: Array<T> & T) -> Array<T> & Nat & T & Bool:
  (a, l) = r
  down.right(~T, ~le, k, x, l, get(~T, a, 1n+k))

def down.at(~T: Data, ~le: T -> T -> Bool, leaf: Bool, +k: Nat, +x: T, a: Array<T>) -> Array<T> & Nat & T & Bool:
  match leaf:
    case True{}:
      (a, k, x, True{})
    case False{}:
      down.left(~T, ~le, k, x, get(~T, a, k))

def down(~T: Data, ~le: T -> T -> Bool, fuel: Nat, s: Array<T> & Nat & T & Bool, +i: Nat, +n: Nat, +x: T) -> Array<T>:
  match fuel:
    case 0n:
      (a, j, y, stop) = s
      put(~T, a, i, x)
    case 1n+p:
      (a, +j, y, stop) = s
      match stop:
        case True{}:
          put(~T, a, i, x)
        case False{}:
          +k = Nat.double(j)
          down(~T, ~le, p, down.at(~T, ~le, Nat.is_lt(n, k), k, x, put(~T, a, i, y)), j, n, x)

def pop.last(~T: Data, ~le: T -> T -> Bool, +n: Nat, d: Nat, cap: Nat, seed: T, top: T, r: Array<T> & T) -> AHeap<T> & Maybe<&2, T>:
  (a, +x) = r
  buf = down(~T, ~le, n, down.at(~T, ~le, Nat.is_lt(n, 2n), 2n, x, a), 1n, n, x)
  (AHeap{n, d, cap, seed, buf}, Some{top})

def pop.top(~T: Data, ~le: T -> T -> Bool, +n: Nat, d: Nat, cap: Nat, seed: T, r: Array<T> & T) -> AHeap<T> & Maybe<&2, T>:
  (a, x) = r
  pop.last(~T, ~le, n, d, cap, seed, x, get(~T, a, 1n+n))

def pop(~T: Data, ~le: T -> T -> Bool, h: AHeap<T>) -> AHeap<T> & Maybe<&2, T>:
  match h:
    case AHNil{}:
      (AHNil{}, None{})
    case AHeap{0n, d, cap, seed, a}:
      (AHeap{0n, d, cap, seed, a}, None{})
    case AHeap{1n+n, d, cap, seed, a}:
      pop.top(~T, ~le, n, d, cap, seed, get(~T, a, 1n))

def build(~T: Data, ~le: T -> T -> Bool, xs: List<&2, T>, h: AHeap<T>) -> AHeap<T>:
  match xs:
    case Nil{}:
      h
    case Con{x, t}:
      build(~T, ~le, t, push(~T, ~le, h, x))

def from_list(~T: Data, ~le: T -> T -> Bool, xs: List<&2, T>) -> AHeap<T>:
  build(~T, ~le, xs, new(~T))

def drain(~T: Data, ~le: T -> T -> Bool, fuel: Nat, r: AHeap<T> & Maybe<&2, T>) -> List<&2, T>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+p:
      (h, m) = r
      match m:
        case None{}:
          Nil{}
        case Some{x}:
          Con{x, drain(~T, ~le, p, pop(~T, ~le, h))}

def to_list.size(~T: Data, ~le: T -> T -> Bool, r: AHeap<T> & Nat) -> List<&2, T>:
  (h, n) = r
  drain(~T, ~le, n, pop(~T, ~le, h))

def to_list(~T: Data, ~le: T -> T -> Bool, h: AHeap<T>) -> List<&2, T>:
  to_list.size(~T, ~le, size(~T, h))

def sort(~T: Data, ~le: T -> T -> Bool, xs: List<&2, T>) -> List<&2, T>:
  to_list(~T, ~le, from_list(~T, ~le, xs))
