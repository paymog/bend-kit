import Base
import ./hpack-concat-layout.bend as Layout
import ./hpack-concat-model.bend as Model
import ./hpack-concat-reads.bend as Reads
import ./frame-bytes-proof.bend as Wire
import ../bytes/LAWS.bend as ByteLaws
import ../bytes/append-proof.bend as Packed
import ../bytes/buffer-proof.bend as Buffer
import ../bytes/hub-proof.bend as Hub
import ../lemmas/array.bend as Tree

# The Nat measurement is exact before the packed concat sums its U32 lengths.
def length.piece(+n: U32, +t: Tree.Tree<U32>) -> {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}:
  Reads.length(n, t, Hub.to_string.tree(n, t))

def length.join(+n: U32, +t: Tree.Tree<U32>, +r: String, +m: Nat,
    left: {String.length(Wire.text(n, t)) == U32.to_nat(n) : Nat}, right: {String.length(r) == m : Nat}) ->
    {String.length(Wire.text(n, t) ++ r) == Nat.add(U32.to_nat(n), m) : Nat}:
  +s = Wire.text(n, t)
  %Equal.sym(Nat, String.length(s ++ r), Nat.add(String.length(s), String.length(r)), Packed.length_append(s, r)) : {_ == Nat.add(U32.to_nat(n), m) : Nat}
  %left : {Nat.add(String.length(s), String.length(r)) == Nat.add(_, m) : Nat}
  %right : {Nat.add(String.length(s), String.length(r)) == Nat.add(String.length(s), _) : Nat}
  {==}

def length(+xs: Layout.Pieces()) -> {String.length(Model.text(xs)) == ByteLaws.total(Buffer.rl(xs)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{Tuple{+n, +t}, +tail}:
      length.join(n, t, Model.text(tail), ByteLaws.total(Buffer.rl(tail)), length.piece(n, t), length(tail))

def size(+n: U32, +t: Tree.Tree<U32>, +s: String, seen: {Wire.text(n, t) == s : String}) ->
    {String.length(s) == U32.to_nat(n) : Nat}:
  %seen : {String.length(_) == U32.to_nat(n) : Nat}
  length.piece(n, t)

def text.cons(+n: U32, +t: Tree.Tree<U32>, +xs: Layout.Pieces(), +s: String, +rest: String,
    head: {Wire.text(n, t) == s : String}, tail: {Model.text(xs) == rest : String}) ->
    {Model.text(Con{(n, t), xs}) == s ++ rest : String}:
  %head : {Wire.text(n, t) ++ Model.text(xs) == _ ++ rest : String}
  %tail : {Wire.text(n, t) ++ Model.text(xs) == Wire.text(n, t) ++ _ : String}
  {==}
