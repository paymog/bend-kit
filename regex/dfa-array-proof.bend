import Base
import ../lemmas/array.bend as T
import ../bits/array-proof.bend as Index
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

def put.go(-A: Data, t: T.Tree<A>, +n: U32, +i: U32, +v: A, low: Bool) -> T.Tree<A>:
  match t low:
    case T.Leaf{x} _:
      T.Leaf{v}
    case T.Node{l, r} True{}:
      T.Node{put.go(A, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))), r}
    case T.Node{l, r} False{}:
      +j = U32.sub(i, U32.shr(n))
      T.Node{l, put.go(A, r, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n))))}

def put(-A: Data, +t: T.Tree<A>, +i: U32, +v: A) -> T.Tree<A>:
  +n = T.size(A, t)
  put.go(A, t, n, T.J(i, n), v, T.Z(i, n))

def swap.go(-A: Data, +t: T.Tree<A>, +n: U32, +i: U32, +v: A, +low: Bool) ->
    {(T.reify(A, put.go(A, t, n, i, v, low)), T.read.go(A, t, n, i, low)) == Array.swap.go(A, T.reify(A, t), n, i, v, low) : Array<A> & A}:
  match t low:
    case T.Leaf{x} _:
      {==}
    case T.Node{l, r} True{}:
      %swap.go(A, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n)))) :
        {(T.reify(A, put.go(A, t, n, i, v, True{})), T.read.go(A, t, n, i, True{})) == Array.swap.lo(A, T.reify(A, r), _) : Array<A> & A}
      {==}
    case T.Node{l, r} False{}:
      +j = U32.sub(i, U32.shr(n))
      %swap.go(A, r, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n)))) :
        {(T.reify(A, put.go(A, t, n, i, v, False{})), T.read.go(A, t, n, i, False{})) == Array.swap.hi(A, T.reify(A, l), _) : Array<A> & A}
      {==}

def put.bridge(-A: Data, +t: T.Tree<A>, +i: U32, +v: A) ->
    {T.reify(A, put(A, t, i, v)) == Array.set(A, T.reify(A, t), i, v) : Array<A>}:
  +n = T.size(A, t)
  %T.tree_size(A, t) : {T.reify(A, put(A, t, i, v)) == Array.set.fin(A, Array.swap.at(A, i, v, _)) : Array<A>}
  %swap.go(A, t, n, T.J(i, n), v, T.Z(i, n)) : {T.reify(A, put(A, t, i, v)) == Array.set.fin(A, _) : Array<A>}
  {==}

def put.size.go(-A: Data, +t: T.Tree<A>, +n: U32, +i: U32, +v: A, +low: Bool) ->
    {T.size(A, put.go(A, t, n, i, v, low)) == T.size(A, t) : U32}:
  match t low:
    case T.Leaf{x} _:
      {==}
    case T.Node{l, r} True{}:
      +h = put.size.go(A, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))))
      Equal.cong(U32, U32, x => U32.shl(x), T.size(A, put.go(A, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))))), T.size(A, l), h)
    case T.Node{l, r} False{}:
      {==}

def put.current.go(-A: Data, +t: T.Tree<A>, +n: U32, +i: U32, +low: Bool) ->
    {put.go(A, t, n, i, T.read.go(A, t, n, i, low), low) == t : T.Tree<A>}:
  match t low:
    case T.Leaf{x} _:
      {==}
    case T.Node{l, r} True{}:
      +n2 = U32.shr(n)
      +b = U32.is_lt(i, U32.shr(n2))
      Equal.cong(T.Tree<A>, T.Tree<A>, x => T.Node{x, r},
        put.go(A, l, n2, i, T.read.go(A, l, n2, i, b), b), l, put.current.go(A, l, n2, i, b))
    case T.Node{l, r} False{}:
      +j = U32.sub(i, U32.shr(n))
      +n2 = U32.shr(n)
      +b = U32.is_lt(j, U32.shr(n2))
      Equal.cong(T.Tree<A>, T.Tree<A>, x => T.Node{l, x},
        put.go(A, r, n2, j, T.read.go(A, r, n2, j, b), b), r, put.current.go(A, r, n2, j, b))

def put.current(-A: Data, +t: T.Tree<A>, +i: U32, +v: A, eq: {T.read(A, t, i) == v : A}) ->
    {Array.set(A, T.reify(A, t), i, v) == T.reify(A, t) : Array<A>}:
  +n = T.size(A, t)
  %put.bridge(A, t, i, v) : {_ == T.reify(A, t) : Array<A>}
  %eq : {T.reify(A, put(A, t, i, _)) == T.reify(A, t) : Array<A>}
  Equal.cong(T.Tree<A>, Array<A>, x => T.reify(A, x), put(A, t, i, T.read(A, t, i)), t,
    put.current.go(A, t, n, T.J(i, n), T.Z(i, n)))

def Shape(-A: Data, depth: Nat, t: T.Tree<A>) -> Data:
  match depth t:
    case 0n T.Leaf{x}:
      Unit
    case 0n T.Node{l, r}:
      Empty
    case 1n+d T.Leaf{x}:
      Empty
    case 1n+d T.Node{l, r}:
      +Sigma<Shape(A, d, l), _ => Shape(A, d, r)>

def shape.size(-A: Data, +depth: Nat, +t: T.Tree<A>, h: Shape(A, depth, t)) ->
    {T.size(A, t) == Index.size(Index.zeros(depth)) : U32}:
  match depth t:
    case 0n T.Leaf{x}:
      {==}
    case 0n T.Node{l, r}:
      match h:
    case 1n+d T.Leaf{x}:
      match h:
    case 1n++d T.Node{+l, r}:
      (hl, _) = h
      Equal.cong(U32, U32, x => U32.shl(x), T.size(A, l), Index.size(Index.zeros(d)), shape.size(A, d, l, hl))

def put.shape.go(-A: Data, +depth: Nat, +t: T.Tree<A>, +n: U32, +i: U32, +v: A, +low: Bool,
    h: Shape(A, depth, t)) -> Shape(A, depth, put.go(A, t, n, i, v, low)):
  match depth t low:
    case 0n T.Leaf{x} _:
      Unit{}
    case 0n T.Node{l, r} _:
      match h:
    case 1n+d T.Leaf{x} _:
      match h:
    case 1n++d T.Node{+l, r} True{}:
      (hl, hr) = h
      (put.shape.go(A, d, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))), hl), hr)
    case 1n++d T.Node{l, +r} False{}:
      (hl, hr) = h
      +j = U32.sub(i, U32.shr(n))
      (hl, put.shape.go(A, d, r, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n))), hr))

def put.shape(-A: Data, +d: Nat, +t: T.Tree<A>, +i: U32, +v: A, h: Shape(A, d, t)) ->
    Shape(A, d, put(A, t, i, v)):
  +n = T.size(A, t)
  put.shape.go(A, d, t, n, T.J(i, n), v, T.Z(i, n), h)

def put.same.go(-A: Data, +t: T.Tree<A>, +n: U32, +i: U32, +v: A, +low: Bool) ->
    {T.read.go(A, put.go(A, t, n, i, v, low), n, i, low) == v : A}:
  match t low:
    case T.Leaf{x} _:
      {==}
    case T.Node{l, r} True{}:
      put.same.go(A, l, U32.shr(n), i, v, U32.is_lt(i, U32.shr(U32.shr(n))))
    case T.Node{l, r} False{}:
      +j = U32.sub(i, U32.shr(n))
      put.same.go(A, r, U32.shr(n), j, v, U32.is_lt(j, U32.shr(U32.shr(n))))

def put.same(-A: Data, +t: T.Tree<A>, +i: U32, +v: A) ->
    {T.read(A, put(A, t, i, v), i) == v : A}:
  +n = T.size(A, t)
  +s = T.size(A, put(A, t, i, v))
  %Equal.sym(U32, s, n, put.size.go(A, t, n, T.J(i, n), v, T.Z(i, n))) :
    {T.read.go(A, put(A, t, i, v), _, T.J(i, _), T.Z(i, _)) == v : A}
  put.same.go(A, t, n, T.J(i, n), v, T.Z(i, n))

def put.other.go(-A: Data, +depth: Nat, +t: T.Tree<A>, +n: U32, +i: U32, +j: U32, +v: A,
    +zi: Bool, +zj: Bool, h: Shape(A, depth, t), sep: Index.separate(depth, n, i, j, zi, zj)) ->
    {T.read.go(A, put.go(A, t, n, i, v, zi), n, j, zj) == T.read.go(A, t, n, j, zj) : A}:
  match depth t zi zj:
    case 0n T.Leaf{x} _ _:
      match sep:
    case 0n T.Node{l, r} _ _:
      match h:
    case 1n+d T.Leaf{x} _ _:
      match h:
    case 1n++d T.Node{+l, r} True{} True{}:
      (hl, _) = h
      +n2 = U32.shr(n)
      put.other.go(A, d, l, n2, i, j, v, U32.is_lt(i, U32.shr(n2)), U32.is_lt(j, U32.shr(n2)), hl, sep)
    case 1n+d T.Node{l, r} True{} False{}:
      {==}
    case 1n+d T.Node{l, r} False{} True{}:
      {==}
    case 1n++d T.Node{l, +r} False{} False{}:
      (_, hr) = h
      +n2 = U32.shr(n)
      +i2 = U32.sub(i, n2)
      +j2 = U32.sub(j, n2)
      put.other.go(A, d, r, n2, i2, j2, v, U32.is_lt(i2, U32.shr(n2)), U32.is_lt(j2, U32.shr(n2)), hr, sep)

def put.other.at(-A: Data, +d: Nat, +t: T.Tree<A>, +i: U32, +j: U32, +v: A,
    h: Shape(A, d, t), sep: Index.separate(d, T.size(A, t), T.J(i, T.size(A, t)), T.J(j, T.size(A, t)),
      T.Z(i, T.size(A, t)), T.Z(j, T.size(A, t)))) ->
    {T.read(A, put(A, t, i, v), j) == T.read(A, t, j) : A}:
  +n = T.size(A, t)
  +s = T.size(A, put(A, t, i, v))
  %Equal.sym(U32, s, n, put.size.go(A, t, n, T.J(i, n), v, T.Z(i, n))) :
    {T.read.go(A, put(A, t, i, v), _, T.J(j, _), T.Z(j, _)) == T.read(A, t, j) : A}
  put.other.go(A, d, t, n, T.J(i, n), T.J(j, n), v, T.Z(i, n), T.Z(j, n), h, sep)

def put.other(-A: Data, +d: Nat, +t: T.Tree<A>, +i: U32, +j: U32, +v: A, +h: Shape(A, d, t),
    hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), Lemmas.pow2(d)), hj: N.lt(U32.to_nat(j), Lemmas.pow2(d)),
    ne: {U32.is_eq(i, j) == False{} : Bool}) -> {T.read(A, put(A, t, i, v), j) == T.read(A, t, j) : A}:
  put.other.at(A, d, t, i, j, v, h, Index.separate_in_range(d, T.size(A, t), i, j, hd, hi, hj, ne, shape.size(A, d, t, h)))

def fill(-A: Data, d: Nat, +v: A) -> T.Tree<A>:
  match d:
    case 0n:
      T.Leaf{v}
    case 1n++p:
      +next = fill(A, p, v)
      T.Node{next, next}

def fill.bridge(-A: Data, +d: Nat, +v: A) -> {T.reify(A, fill(A, d, v)) == Array.new(A, d, v) : Array<A>}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      %fill.bridge(A, p, v) : {ANode{T.reify(A, fill(A, p, v)), T.reify(A, fill(A, p, v))} == ANode{_, _} : Array<A>}
      {==}

def fill.shape(-A: Data, +d: Nat, +v: A) -> Shape(A, d, fill(A, d, v)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      +h = fill.shape(A, p, v)
      (h, h)

def fill.read.go(-A: Data, +d: Nat, +v: A, +n: U32, +i: U32, +low: Bool) ->
    {T.read.go(A, fill(A, d, v), n, i, low) == v : A}:
  match d low:
    case 0n _:
      {==}
    case 1n++p True{}:
      fill.read.go(A, p, v, U32.shr(n), i, U32.is_lt(i, U32.shr(U32.shr(n))))
    case 1n++p False{}:
      +j = U32.sub(i, U32.shr(n))
      fill.read.go(A, p, v, U32.shr(n), j, U32.is_lt(j, U32.shr(U32.shr(n))))

def fill.read(-A: Data, +d: Nat, +v: A, +i: U32) -> {T.read(A, fill(A, d, v), i) == v : A}:
  +n = T.size(A, fill(A, d, v))
  fill.read.go(A, d, v, n, T.J(i, n), T.Z(i, n))
