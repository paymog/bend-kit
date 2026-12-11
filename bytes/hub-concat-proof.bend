import Base
import ./bytes.bend as L
import ./buffer-proof.bend as B
import ./append-proof.bend as P
import ./hub-proof.bend as H
import ../lemmas/array.bend as T
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Piece() -> Data:
  +Sigma<U32, _ => T.Tree<U32>>

def buffers(ys: List<&2, Piece()>) -> List<&1, Bytes.Bytes>:
  match ys:
    case Nil{}: Nil{}
    case Con{Tuple{n, t}, rest}: Bytes.Bytes{n, T.reify(U32, t)} <> buffers(rest)

def total(+ys: List<&2, Piece()>, +n: U32) -> {Bytes.concat.total(buffers(ys), n) == (buffers(ys), B.tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}:
  match ys:
    case Nil{}: {==}
    case Con{Tuple{+l, +t}, +rest}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(rest), U32.add(n, l)), (buffers(rest), B.tsum(rest, U32.add(n, l))), total(rest, U32.add(n, l))) :
        {Bytes.concat.total.con(Bytes.Bytes{l, T.reify(U32, t)}, _) == (buffers(ys), B.tsum(ys, n)) : List<&1, Bytes.Bytes> & U32}
      {==}

def go(+ys: List<&2, Piece()>, +t: T.Tree<U32>, +at: U32) ->
  {Bytes.concat.go(buffers(ys), T.reify(U32, t), at) == L.concat.go(B.rl(ys), T.reify(U32, t), at) : Array<U32>}:
  match ys:
    case Nil{}: {==}
    case Con{Tuple{+n, +src}, +rest}:
      +next = P.copy(n, src, t, 0, at)
      +j = U32.add(at, n)
      %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(n, T.reify(U32, src), T.reify(U32, t), 0, at), (T.reify(U32, src), T.reify(U32, next)), H.copy_bridge(n, src, t, 0, at)) :
        {Bytes.concat.go(buffers(rest), Bytes.dst(_), j) == L.concat.go(B.rl(rest), L.dst(L.copy(n, T.reify(U32, src), T.reify(U32, t), 0, at)), j) : Array<U32>}
      %Equal.sym(Array<U32> & Array<U32>, L.copy(n, T.reify(U32, src), T.reify(U32, t), 0, at), (T.reify(U32, src), T.reify(U32, next)), P.copy_bridge(n, src, t, 0, at)) :
        {Bytes.concat.go(buffers(rest), T.reify(U32, next), j) == L.concat.go(B.rl(rest), L.dst(_), j) : Array<U32>}
      go(rest, next, j)

def concat.of(+ys: List<&2, Piece()>, +n: U32) ->
  {Bytes.concat.of((buffers(ys), n)) == H.to_hub(L.concat.of((B.rl(ys), n))) : Bytes.Bytes}:
  %H.alloc.model(n) : {Bytes.Bytes{n, Bytes.concat.go(buffers(ys), _, 0)} == Bytes.Bytes{n, L.concat.go(B.rl(ys), L.alloc(n), 0)} : Bytes.Bytes}
  %P.fresh_bridge(L.depth(L.words(n))) : {Bytes.Bytes{n, Bytes.concat.go(buffers(ys), T.reify(U32, P.alloc(n)), 0)} == Bytes.Bytes{n, L.concat.go(B.rl(ys), _, 0)} : Bytes.Bytes}
  Equal.cong(Array<U32>, Bytes.Bytes, a => Bytes.Bytes{n, a}, Bytes.concat.go(buffers(ys), T.reify(U32, P.alloc(n)), 0), L.concat.go(B.rl(ys), T.reify(U32, P.alloc(n)), 0),
    go(ys, P.alloc(n), 0))

def concat(+ys: List<&2, Piece()>) -> {Bytes.concat(buffers(ys)) == H.to_hub(L.concat(B.rl(ys))) : Bytes.Bytes}:
  +n = B.tsum(ys, 0)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(ys), 0), (buffers(ys), n), total(ys, 0)) :
    {Bytes.concat.of(_) == H.to_hub(L.concat(B.rl(ys))) : Bytes.Bytes}
  %Equal.sym(List<&1, L.Bytes> & U32, L.concat.total(B.rl(ys), 0), (B.rl(ys), n), B.concat_total(ys, 0)) :
    {Bytes.concat.of((buffers(ys), n)) == H.to_hub(L.concat.of(_)) : Bytes.Bytes}
  concat.of(ys, n)
