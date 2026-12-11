import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/bytes.bend as Local
import ../bytes/LAWS.bend as Laws
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/append-proof.bend as Packed
import ../bytes/hub-proof.bend as Hub
import ./packed-append-proof.bend as Bytes

def wires(xs: List<&2, Bytes.View>) -> List<&1, B.Bytes>:
  match xs:
    case Nil{}: Nil{}
    case Con{x, t}: Con{Bytes.wire(x), wires(t)}

def trees(xs: List<&2, Bytes.View>) -> List<&2, +Sigma<U32, _ => Tree.Tree<U32>>>:
  match xs:
    case Nil{}: Nil{}
    case Con{Bytes.View{n, t}, rest}: Con{(n, t), trees(rest)}

def total(+xs: List<&2, Bytes.View>, +n: U32) ->
    {B.concat.total(wires(xs), n) == (wires(xs), Buffer.tsum(trees(xs), n)) : List<&1, B.Bytes> & U32}:
  match xs:
    case Nil{}: {==}
    case Con{Bytes.View{+m, +t}, +rest}:
      %Equal.sym(List<&1, B.Bytes> & U32, B.concat.total(wires(rest), U32.add(n, m)),
          (wires(rest), Buffer.tsum(trees(rest), U32.add(n, m))), total(rest, U32.add(n, m))) :
        {B.concat.total.con(Bytes.wire(Bytes.View{m, t}), _) == (wires(xs), Buffer.tsum(trees(xs), n)) : List<&1, B.Bytes> & U32}
      {==}

def copy(xs: List<&2, Bytes.View>, out: Tree.Tree<U32>, +at: U32) -> Tree.Tree<U32>:
  match xs:
    case Nil{}: out
    case Con{Bytes.View{+n, t}, rest}: copy(rest, Packed.copy(n, t, out, 0, at), U32.add(at, n))

def go(+xs: List<&2, Bytes.View>, +out: Tree.Tree<U32>, +at: U32) ->
    {B.concat.go(wires(xs), Tree.reify(U32, out), at) == Tree.reify(U32, copy(xs, out, at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Bytes.View{+n, +t}, +rest}:
      +next = Packed.copy(n, t, out, 0, at)
      %Equal.sym(Array<U32> & Array<U32>, B.copy(n, Tree.reify(U32, t), Tree.reify(U32, out), 0, at),
          (Tree.reify(U32, t), Tree.reify(U32, next)), Hub.copy_bridge(n, t, out, 0, at)) :
        {B.concat.go(wires(rest), B.dst(_), U32.add(at, n)) == Tree.reify(U32, copy(xs, out, at)) : Array<U32>}
      go(rest, next, U32.add(at, n))

def local_go(+xs: List<&2, Bytes.View>, +out: Tree.Tree<U32>, +at: U32) ->
    {Local.concat.go(Buffer.rl(trees(xs)), Tree.reify(U32, out), at) == Tree.reify(U32, copy(xs, out, at)) : Array<U32>}:
  match xs:
    case Nil{}: {==}
    case Con{Bytes.View{+n, +t}, +rest}:
      +next = Packed.copy(n, t, out, 0, at)
      %Equal.sym(Array<U32> & Array<U32>, Local.copy(n, Tree.reify(U32, t), Tree.reify(U32, out), 0, at),
          (Tree.reify(U32, t), Tree.reify(U32, next)), Packed.copy_bridge(n, t, out, 0, at)) :
        {Local.concat.go(Buffer.rl(trees(rest)), Local.dst(_), U32.add(at, n)) == Tree.reify(U32, copy(xs, out, at)) : Array<U32>}
      local_go(rest, next, U32.add(at, n))

def concat(+xs: List<&2, Bytes.View>) -> Bytes.View:
  +n = Buffer.tsum(trees(xs), 0)
  Bytes.View{n, copy(xs, Packed.alloc(n), 0)}

def bridge(+xs: List<&2, Bytes.View>) -> {B.concat(wires(xs)) == Bytes.wire(concat(xs)) : B.Bytes}:
  +n = Buffer.tsum(trees(xs), 0)
  %Equal.sym(List<&1, B.Bytes> & U32, B.concat.total(wires(xs), 0), (wires(xs), n), total(xs, 0)) :
    {B.concat.of(_) == Bytes.wire(concat(xs)) : B.Bytes}
  %Hub.alloc.model(n) : {B.Bytes{n, B.concat.go(wires(xs), _, 0)} == Bytes.wire(concat(xs)) : B.Bytes}
  %Equal.sym(Array<U32>, B.concat.go(wires(xs), Tree.reify(U32, Packed.alloc(n)), 0), Tree.reify(U32, copy(xs, Packed.alloc(n), 0)), go(xs, Packed.alloc(n), 0)) :
    {B.Bytes{n, _} == Bytes.wire(concat(xs)) : B.Bytes}
  {==}

def local_bridge(+xs: List<&2, Bytes.View>) -> {Local.concat(Buffer.rl(trees(xs))) == Bytes.local(concat(xs)) : Local.Bytes}:
  +n = Buffer.tsum(trees(xs), 0)
  +ys = trees(xs)
  %Equal.sym(List<&1, Local.Bytes> & U32, Local.concat.total(Buffer.rl(ys), 0), (Buffer.rl(ys), n), Buffer.concat_total(ys, 0)) :
    {Local.concat.of(_) == Bytes.local(concat(xs)) : Local.Bytes}
  %Packed.fresh_bridge(Local.depth(Local.words(n))) : {Local.Bytes{n, Local.concat.go(Buffer.rl(ys), _, 0)} == Bytes.local(concat(xs)) : Local.Bytes}
  %Equal.sym(Array<U32>, Local.concat.go(Buffer.rl(ys), Tree.reify(U32, Packed.alloc(n)), 0), Tree.reify(U32, copy(xs, Packed.alloc(n), 0)), local_go(xs, Packed.alloc(n), 0)) :
    {Local.Bytes{n, _} == Bytes.local(concat(xs)) : Local.Bytes}
  {==}

def facts(+xs: List<&2, Bytes.View>, +bound: Nat, valid: Laws.all_canonical(Buffer.rl(trees(xs))),
    +fit: Bytes.room(Laws.total(Buffer.rl(trees(xs))), bound), +wide: N.le(bound, L.pow2(32n))) ->
    {Bytes.observe(concat(xs)) == Laws.cat(Buffer.rl(trees(xs))) : String} & Bytes.Canonical(concat(xs)):
  %local_bridge(xs) : {Local.to_string(_) == Laws.cat(Buffer.rl(trees(xs))) : String} & {Local.canonical(_) == True{} : Bool}
  Buffer.concat_tree(trees(xs), bound, valid, fit, wide)
