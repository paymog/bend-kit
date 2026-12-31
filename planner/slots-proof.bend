import Base
import ../lemmas/array.bend as A

# Array.set follows the same masked path as Array.get, even when indices wrap.
def put.go(-T: Data, t: A.Tree<T>, +n: U32, +i: U32, left: Bool, v: T) -> A.Tree<T>:
  match t left:
    case A.Leaf{x} _:
      A.Leaf{v}
    case A.Node{a, b} True{}:
      +h = U32.shr(n)
      A.Node{put.go(T, a, h, i, U32.is_lt(i, U32.shr(h)), v), b}
    case A.Node{a, b} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      A.Node{a, put.go(T, b, h, j, U32.is_lt(j, U32.shr(h)), v)}

def put(-T: Data, +t: A.Tree<T>, +i: U32, v: T) -> A.Tree<T>:
  +n = A.size(T, t)
  put.go(T, t, n, A.J(i, n), A.Z(i, n), v)

def swap(-T: Data, t: A.Tree<T>, +n: U32, +i: U32, z: Bool, +v: T) -> {
  (A.reify(T, put.go(T, t, n, i, z, v)), A.read.go(T, t, n, i, z)) == Array.swap.go(T, A.reify(T, t), n, i, v, z) : Array<T> & T}:
  match t z:
    case A.Leaf{x} _:
      {==}
    case A.Node{+a, +b} True{}:
      +h = U32.shr(n)
      %swap(T, a, h, i, U32.is_lt(i, U32.shr(h)), v) : {(A.reify(T, put.go(T, t, n, i, True{}, v)), A.read.go(T, t, n, i, True{})) == Array.swap.lo(T, A.reify(T, b), _) : Array<T> & T}
      {==}
    case A.Node{+a, +b} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      %swap(T, b, h, j, U32.is_lt(j, U32.shr(h)), v) : {(A.reify(T, put.go(T, t, n, i, False{}, v)), A.read.go(T, t, n, i, False{})) == Array.swap.hi(T, A.reify(T, a), _) : Array<T> & T}
      {==}

def set(-T: Data, +t: A.Tree<T>, +i: U32, +v: T) -> {A.reify(T, put(T, t, i, v)) == Array.set(T, A.reify(T, t), i, v) : Array<T>}:
  +n = A.size(T, t)
  %A.tree_size(T, t) : {A.reify(T, put(T, t, i, v)) == Array.set.fin(T, Array.swap.at(T, i, v, _)) : Array<T>}
  %swap(T, t, n, A.J(i, n), A.Z(i, n), v) : {A.reify(T, put(T, t, i, v)) == Array.set.fin(T, _) : Array<T>}
  {==}

def size.go(-T: Data, t: A.Tree<T>, +n: U32, +i: U32, z: Bool, +v: T) -> {A.size(T, t) == A.size(T, put.go(T, t, n, i, z, v)) : U32}:
  match t z:
    case A.Leaf{x} _:
      {==}
    case A.Node{+a, b} True{}:
      +h = U32.shr(n)
      %size.go(T, a, h, i, U32.is_lt(i, U32.shr(h)), v) : {U32.shl(A.size(T, a)) == U32.shl(_) : U32}
      {==}
    case A.Node{a, b} False{}:
      {==}

def size(-T: Data, +t: A.Tree<T>, +i: U32, +v: T) -> {A.size(T, t) == A.size(T, put(T, t, i, v)) : U32}:
  size.go(T, t, A.size(T, t), A.J(i, A.size(T, t)), A.Z(i, A.size(T, t)), v)

def restore.go(-T: Data, t: A.Tree<T>, +n: U32, +i: U32, z: Bool, +v: T) -> {
  t == put.go(T, put.go(T, t, n, i, z, v), n, i, z, A.read.go(T, t, n, i, z)) : A.Tree<T>}:
  match t z:
    case A.Leaf{x} _:
      {==}
    case A.Node{+a, +b} True{}:
      +h = U32.shr(n)
      %restore.go(T, a, h, i, U32.is_lt(i, U32.shr(h)), v) : {A.Node{a, b} == A.Node{_, b} : A.Tree<T>}
      {==}
    case A.Node{+a, +b} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      %restore.go(T, b, h, j, U32.is_lt(j, U32.shr(h)), v) : {A.Node{a, b} == A.Node{a, _} : A.Tree<T>}
      {==}

def restore(-T: Data, +t: A.Tree<T>, +i: U32, +v: T) -> {t == put(T, put(T, t, i, v), i, A.read(T, t, i)) : A.Tree<T>}:
  +n = A.size(T, t)
  %size(T, t, i, v) : {t == put.go(T, put(T, t, i, v), _, A.J(i, _), A.Z(i, _), A.read(T, t, i)) : A.Tree<T>}
  restore.go(T, t, n, A.J(i, n), A.Z(i, n), v)

def same.go(-T: Data, t: A.Tree<T>, +n: U32, +i: U32, z: Bool, +v: T) -> {v == A.read.go(T, put.go(T, t, n, i, z, v), n, i, z) : T}:
  match t z:
    case A.Leaf{x} _:
      {==}
    case A.Node{a, b} True{}:
      +h = U32.shr(n)
      same.go(T, a, h, i, U32.is_lt(i, U32.shr(h)), v)
    case A.Node{a, b} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      same.go(T, b, h, j, U32.is_lt(j, U32.shr(h)), v)

def same(-T: Data, +t: A.Tree<T>, +i: U32, +v: T) -> {v == A.read(T, put(T, t, i, v), i) : T}:
  +n = A.size(T, t)
  %size(T, t, i, v) : {v == A.read.go(T, put(T, t, i, v), _, A.J(i, _), A.Z(i, _)) : T}
  same.go(T, t, n, A.J(i, n), A.Z(i, n), v)

def blank(-T: Data, h: Nat, +v: T) -> A.Tree<T>:
  match h:
    case 0n:
      A.Leaf{v}
    case 1n++p:
      +t = blank(T, p, v)
      A.Node{t, t}

def fresh(-T: Data, h: Nat, +v: T) -> {A.reify(T, blank(T, h, v)) == Array.new(T, h, v) : Array<T>}:
  match h:
    case 0n:
      {==}
    case 1n++p:
      %fresh(T, p, v) : {A.reify(T, blank(T, 1n+p, v)) == ANode{_, _} : Array<T>}
      {==}

def empty.go(-T: Data, h: Nat, +v: T, +n: U32, +i: U32, z: Bool) -> {v == A.read.go(T, blank(T, h, v), n, i, z) : T}:
  match h z:
    case 0n _:
      {==}
    case 1n+p True{}:
      +m = U32.shr(n)
      empty.go(T, p, v, m, i, U32.is_lt(i, U32.shr(m)))
    case 1n+p False{}:
      +m = U32.shr(n)
      +j = U32.sub(i, m)
      empty.go(T, p, v, m, j, U32.is_lt(j, U32.shr(m)))

def empty(-T: Data, +h: Nat, +v: T, +i: U32) -> {v == A.read(T, blank(T, h, v), i) : T}:
  +n = A.size(T, blank(T, h, v))
  empty.go(T, h, v, n, A.J(i, n), A.Z(i, n))

# A query unchanged by replacing one bucket is unchanged at every address.
def keep.go(~T: Data, ~K: Data, ~test: T -> K -> Bool, t: A.Tree<T>, +n: U32, +i: U32, z: Bool, +j: U32, y: Bool, +v: T, +k: K,
  h: {test(v, k) == test(A.read.go(T, t, n, i, z), k) : Bool}) ->
  {test(A.read.go(T, put.go(T, t, n, i, z, v), n, j, y), k) == test(A.read.go(T, t, n, j, y), k) : Bool}:
  match t z y:
    case A.Leaf{x} _ _:
      h
    case A.Node{a, b} True{} False{}:
      {==}
    case A.Node{a, b} False{} True{}:
      {==}
    case A.Node{a, b} True{} True{}:
      +m = U32.shr(n)
      keep.go(~T, ~K, ~test, a, m, i, U32.is_lt(i, U32.shr(m)), j, U32.is_lt(j, U32.shr(m)), v, k, h)
    case A.Node{a, b} False{} False{}:
      +m = U32.shr(n)
      +a1 = U32.sub(i, m)
      +b1 = U32.sub(j, m)
      keep.go(~T, ~K, ~test, b, m, a1, U32.is_lt(a1, U32.shr(m)), b1, U32.is_lt(b1, U32.shr(m)), v, k, h)

def keep(~T: Data, ~K: Data, ~test: T -> K -> Bool, +t: A.Tree<T>, +i: U32, +j: U32, +v: T, +k: K,
  h: {test(v, k) == test(A.read(T, t, i), k) : Bool}) ->
  {test(A.read(T, put(T, t, i, v), j), k) == test(A.read(T, t, j), k) : Bool}:
  +n = A.size(T, t)
  %size(T, t, i, v) : {test(A.read.go(T, put(T, t, i, v), _, A.J(j, _), A.Z(j, _)), k) == test(A.read(T, t, j), k) : Bool}
  keep.go(~T, ~K, ~test, t, n, A.J(i, n), A.Z(i, n), A.J(j, n), A.Z(j, n), v, k, h)
