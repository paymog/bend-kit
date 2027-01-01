import Base
import ./hash.bend as H
import ../lemmas/array.bend as A

def arr(t: A.Tree<U32>) -> Array<U32>:
  A.reify(U32, t)

def word(+t: A.Tree<U32>, +i: U32) -> U32:
  A.read(U32, t, i)

def lane(+t: A.Tree<U32>, +i: U32) -> H.W64:
  H.W64{word(t, U32.add(i, 1)), word(t, i)}

def get2(+t: A.Tree<U32>, +i: U32) -> {H.get2(arr(t), i) == (arr(t), lane(t, i)) : Array<U32> & H.W64}:
  %A.tree_get(U32, t, i) : {H.get2.lo(i, _) == (arr(t), lane(t, i)) : Array<U32> & H.W64}
  %A.tree_get(U32, t, U32.add(i, 1)) : {H.get2.of(word(t, i), _) == (arr(t), lane(t, i)) : Array<U32> & H.W64}
  {==}

def words(~T: Data, ~f: T -> @+w: U32 -> T, n: Nat, +t: A.Tree<U32>, +i: U32, h: T) -> T:
  match n:
    case 0n: h
    case 1n+p: words(~T, ~f, p, t, U32.add(i, 1), f(h, word(t, i)))

def lanes(~T: Data, ~f: T -> @+w: H.W64 -> T, n: Nat, +t: A.Tree<U32>, +i: U32, h: T) -> T:
  match n:
    case 0n: h
    case 1n+p: lanes(~T, ~f, p, t, U32.add(i, 2), f(h, lane(t, i)))

def wfrom(~T: Data, ~f: T -> @+w: U32 -> T, n: Nat, +t: A.Tree<U32>, +i: U32, +h: T) ->
    {H.wfrom(~T, ~f, n, arr(t), i, h) == (arr(t), words(~T, ~f, n, t, i, h)) : Array<U32> & T}:
  match n:
    case 0n:
      %A.tree_get(U32, t, i) : {H.wfold(~T, ~f, 0n, _, i, h) == (arr(t), h) : Array<U32> & T}
      {==}
    case 1n+ +p:
      +j = U32.add(i, 1)
      %A.tree_get(U32, t, i) :
        {H.wfold(~T, ~f, 1n+p, _, i, h) == (arr(t), words(~T, ~f, p, t, j, f(h, word(t, i)))) : Array<U32> & T}
      wfrom(~T, ~f, p, t, j, f(h, word(t, i)))

def dfrom(~T: Data, ~f: T -> @+w: H.W64 -> T, n: Nat, +t: A.Tree<U32>, +i: U32, +h: T) ->
    {H.dfrom(~T, ~f, n, arr(t), i, h) == (arr(t), lanes(~T, ~f, n, t, i, h)) : Array<U32> & T}:
  match n:
    case 0n:
      %Equal.sym(Array<U32> & H.W64, H.get2(arr(t), i), (arr(t), lane(t, i)), get2(t, i)) :
        {H.dfold(~T, ~f, 0n, _, i, h) == (arr(t), h) : Array<U32> & T}
      {==}
    case 1n+ +p:
      +j = U32.add(i, 2)
      %Equal.sym(Array<U32> & H.W64, H.get2(arr(t), i), (arr(t), lane(t, i)), get2(t, i)) :
        {H.dfold(~T, ~f, 1n+p, _, i, h) == (arr(t), lanes(~T, ~f, p, t, j, f(h, lane(t, i)))) : Array<U32> & T}
      dfrom(~T, ~f, p, t, j, f(h, lane(t, i)))
