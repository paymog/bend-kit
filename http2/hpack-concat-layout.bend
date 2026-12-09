import Base
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

# Each piece owns its packed tree; reification is only needed at the codec boundary.
def Pieces() -> Data:
  List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>

def buffers(xs: Pieces()) -> List<&1, Bytes.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{Tuple{len, tree}, tail}:
      Con{Bytes.Bytes{len, Tree.reify(U32, tree)}, buffers(tail)}

def total(xs: Pieces(), +at: U32) -> U32:
  match xs:
    case Nil{}: at
    case Con{Tuple{len, tree}, tail}: total(tail, U32.add(at, len))

def total.bridge(+xs: Pieces(), +at: U32) ->
    {Bytes.concat.total(buffers(xs), at) == (buffers(xs), total(xs, at)) : List<&1, Bytes.Bytes> & U32}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+len, +tree}, +tail}:
      %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(tail), U32.add(at, len)),
        (buffers(tail), total(tail, U32.add(at, len))), total.bridge(tail, U32.add(at, len))) :
        {Bytes.concat.total.con(Bytes.Bytes{len, Tree.reify(U32, tree)}, _) == (buffers(xs), total(xs, at)) : List<&1, Bytes.Bytes> & U32}
      {==}

def write(xs: Pieces(), dst: Tree.Tree<U32>, +at: U32) -> Tree.Tree<U32>:
  match xs:
    case Nil{}: dst
    case Con{Tuple{+len, tree}, tail}: write(tail, Packed.copy(len, tree, dst, 0, at), U32.add(at, len))

def write.bridge.step(+len: U32, +src: Tree.Tree<U32>, +tail: Pieces(), +dst: Tree.Tree<U32>, +at: U32,
    copied: {Bytes.copy(len, Tree.reify(U32, src), Tree.reify(U32, dst), 0, at) ==
      (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(len, src, dst, 0, at))) : Array<U32> & Array<U32>},
    next: {Bytes.concat.go(buffers(tail), Tree.reify(U32, Packed.copy(len, src, dst, 0, at)), U32.add(at, len)) ==
      Tree.reify(U32, write(tail, Packed.copy(len, src, dst, 0, at), U32.add(at, len))) : Array<U32>}) ->
    {Bytes.concat.go(buffers(Con{(len, src), tail}), Tree.reify(U32, dst), at) ==
      Tree.reify(U32, write(Con{(len, src), tail}, dst, at)) : Array<U32>}:
  %Equal.sym(Array<U32> & Array<U32>, Bytes.copy(len, Tree.reify(U32, src), Tree.reify(U32, dst), 0, at),
    (Tree.reify(U32, src), Tree.reify(U32, Packed.copy(len, src, dst, 0, at))), copied) :
    {Bytes.concat.go(buffers(tail), Bytes.dst(_), U32.add(at, len)) ==
      Tree.reify(U32, write(tail, Packed.copy(len, src, dst, 0, at), U32.add(at, len))) : Array<U32>}
  next

def write.bridge(+xs: Pieces(), +dst: Tree.Tree<U32>, +at: U32) ->
    {Bytes.concat.go(buffers(xs), Tree.reify(U32, dst), at) == Tree.reify(U32, write(xs, dst, at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+len, +tree}, +tail}:
      write.bridge.step(len, tree, tail, dst, at, Hub.copy_bridge(len, tree, dst, 0, at),
        write.bridge(tail, Packed.copy(len, tree, dst, 0, at), U32.add(at, len)))

def result(+xs: Pieces(), +n: U32) -> Bytes.Bytes:
  Bytes.Bytes{n, Tree.reify(U32, write(xs, Packed.alloc(n), 0))}

def bridge.of(+xs: Pieces(), +n: U32,
    alloc: {Tree.reify(U32, Packed.alloc(n)) == Bytes.alloc(n) : Array<U32>},
    written: {Bytes.concat.go(buffers(xs), Tree.reify(U32, Packed.alloc(n)), 0) ==
      Tree.reify(U32, write(xs, Packed.alloc(n), 0)) : Array<U32>}) ->
    {Bytes.concat.of((buffers(xs), n)) == result(xs, n) : Bytes.Bytes}:
  %alloc : {Bytes.Bytes{n, Bytes.concat.go(buffers(xs), _, 0)} == result(xs, n) : Bytes.Bytes}
  %written : {Bytes.Bytes{n, Bytes.concat.go(buffers(xs), Tree.reify(U32, Packed.alloc(n)), 0)} == Bytes.Bytes{n, _} : Bytes.Bytes}
  {==}

def bridge(+xs: Pieces()) -> {Bytes.concat(buffers(xs)) == result(xs, total(xs, 0)) : Bytes.Bytes}:
  +n = total(xs, 0)
  %Equal.sym(List<&1, Bytes.Bytes> & U32, Bytes.concat.total(buffers(xs), 0), (buffers(xs), n), total.bridge(xs, 0)) :
    {Bytes.concat.of(_) == result(xs, n) : Bytes.Bytes}
  bridge.of(xs, n, Hub.alloc.model(n), write.bridge(xs, Packed.alloc(n), 0))
