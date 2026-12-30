# Heap: a priority queue, as a skew heap ordered by a le you pass in.
#
# The smallest element (by le) sits at the top. push and pop are
# amortized O(log n) over a heap used once (sharing one with + and popping
# both copies can cost more), peek and size are O(1), and sort is
# heapsort. le is a template, as in List.sort: Heap.push(~U32, ~U32.is_le,
# 7, h).
#
# The laws at the bottom are checked every time this file is imported.
import Base

type Heap<-A: Data> is Data:
  HLeaf{}
  HNode{size: Nat, top: A, left: Heap<A>, right: Heap<A>}

def Heap.new(-A: Data) -> Heap<A>:
  HLeaf{}

def Heap.size(-A: Data, h: Heap<A>) -> Nat:
  match h:
    case HLeaf{}:
      0n
    case HNode{n, x, l, r}:
      n

def Heap.peek(-A: Data, h: Heap<A>) -> Maybe<&2, A>:
  match h:
    case HLeaf{}:
      None{}
    case HNode{n, x, l, r}:
      Some{x}

# Put the winning root first and cache the total before swapping. The
# recursive call consumes both heaps without sharing either subtree.
def Heap.order.roots(-A: Data, c: Bool, +na: Nat, x: A, al: Heap<A>, ar: Heap<A>,
  +nb: Nat, y: A, bl: Heap<A>, br: Heap<A>) -> Heap<A> & Heap<A>:
  match c:
    case True{}:
      (HNode{Nat.add(na, nb), x, al, ar}, HNode{nb, y, bl, br})
    case False{}:
      (HNode{Nat.add(na, nb), y, bl, br}, HNode{na, x, al, ar})

def Heap.order(~A: Data, ~le: A -> A -> Bool, fuel: Nat, a: Heap<A>, b: Heap<A>) -> Heap<A> & Heap<A>:
  match fuel a b:
    case 0n _ _:
      (a, b)
    case 1n+f HLeaf{} _:
      (b, HLeaf{})
    case 1n+f HNode{na, x, al, ar} HLeaf{}:
      (HNode{na, x, al, ar}, HLeaf{})
    case 1n+f HNode{na, +x, al, ar} HNode{nb, +y, bl, br}:
      Heap.order.roots(A, le(x, y), na, x, al, ar, nb, y, bl, br)

# The smaller root wins: its right child merges with the other heap and
# becomes the left, and its old left becomes the right (a skew heap's
# swap, which keeps merges short on average). The fuel is the size of both
# heaps: every step takes a root out, so it never runs short.
def Heap.merge.step(~A: Data, ~le: A -> A -> Bool, fuel: Nat, p: Heap<A> & Heap<A>) -> Heap<A>:
  match fuel:
    case 0n:
      (a, b) = p
      a
    case 1n+ +f:
      (a, b) = p
      match a b:
        case HLeaf{} _:
          HLeaf{}
        case HNode{n, x, l, r} HLeaf{}:
          HNode{n, x, l, r}
        case HNode{n, x, l, r} HNode{m, y, bl, br}:
          HNode{n, x, Heap.merge.step(~A, ~le, f, Heap.order(~A, ~le, f, r, HNode{m, y, bl, br})), l}

def Heap.merge.go(~A: Data, ~le: A -> A -> Bool, +fuel: Nat, a: Heap<A>, b: Heap<A>) -> Heap<A>:
  Heap.merge.step(~A, ~le, fuel, Heap.order(~A, ~le, fuel, a, b))

def Heap.merge(
  ~A: Data, ~le: A -> A -> Bool, +a: Heap<A>, +b: Heap<A>
) -> Heap<A>:
  Heap.merge.go(~A, ~le, Nat.add(Heap.size(A, a), Heap.size(A, b)), a, b)

# Insert down the right spine, exchanging the new key with the root
# if it is smaller. Swap children on the way back, just as in merge.
def Heap.push.node(
  ~A: Data, ~le: A -> A -> Bool, +n: Nat, root: A, other: A, l: Heap<A>, r: Heap<A>
) -> Heap<A>:
  HNode{1n+n, root, Heap.merge.go(~A, ~le, n, r, HNode{1n, other, HLeaf{}, HLeaf{}}), l}

def Heap.push(~A: Data, ~le: A -> A -> Bool, +x: A, h: Heap<A>) -> Heap<A>:
  match h:
    case HLeaf{}:
      HNode{1n, x, HLeaf{}, HLeaf{}}
    case HNode{n, +y, l, r}:
      +left = le(x, y)
      Heap.push.node(~A, ~le, n, Bool.pick(A, left, x, y), Bool.pick(A, left, y, x), l, r)

# the top, and the heap without it; None on an empty heap
def Heap.pop(
  ~A: Data, ~le: A -> A -> Bool, h: Heap<A>
) -> Maybe<&1, A & Heap<A>>:
  match h:
    case HLeaf{}:
      None{}
    case HNode{n, x, l, r}:
      Some{(x, Heap.merge(~A, ~le, l, r))}

def Heap.from_list(~A: Data, ~le: A -> A -> Bool, xs: List<&2, A>) -> Heap<A>:
  match xs:
    case Nil{}:
      HLeaf{}
    case h <> t:
      Heap.push(~A, ~le, h, Heap.from_list(~A, ~le, t))

def Heap.to_list.go(
  ~A: Data, ~le: A -> A -> Bool, fuel: Nat, h: Heap<A>
) -> List<&2, A>:
  match fuel:
    case 0n:
      Nil{}
    case 1n+f:
      match h:
        case HLeaf{}:
          Nil{}
        case HNode{n, x, l, r}:
          x <> Heap.to_list.go(~A, ~le, f, Heap.merge(~A, ~le, l, r))

# the elements, smallest first
def Heap.to_list(~A: Data, ~le: A -> A -> Bool, +h: Heap<A>) -> List<&2, A>:
  Heap.to_list.go(~A, ~le, Heap.size(A, h), h)

# heapsort
def Heap.sort(~A: Data, ~le: A -> A -> Bool, xs: List<&2, A>) -> List<&2, A>:
  Heap.to_list(~A, ~le, Heap.from_list(~A, ~le, xs))

# Laws
# ----

# LAW: popping what was pushed onto an empty heap gives it back
law Heap.pop.push_new:
  for -x: U32
  {Heap.pop(~U32, ~U32.is_le, Heap.push(~U32, ~U32.is_le, x, Heap.new(U32)))
   == Some{(x, Heap.new(U32))} : Maybe<&1, U32 & Heap<U32>>}

def Heap.pop.push_new(x):
  {==}

# LAW: a push adds one to the size
law Heap.size.push:
  for -x: U32
  for  h: Heap<U32>
  {Heap.size(U32, Heap.push(~U32, ~U32.is_le, x, h))
   == 1n+Heap.size(U32, h) : Nat}

def Heap.size.push(x, h):
  match h:
    case HLeaf{}:
      {==}
    case HNode{n, y, l, r}:
      {==}
