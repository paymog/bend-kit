# A slice that starts at the end of the buffer has length 0.
import Base
import ../bytes/canonical-model.bend as Model
import ../bytes/lane-proof.bend as Lane
import ../bytes/slice-proof.bend as Slice
import ./frame-len-proof.bend as Len
import ./frame-window-proof.bend as Window
import ../bytes/append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def cmp_self(+n: U32) -> {U32.cmp(n, n) == EQ{} : Cmp}:
  match n:
    case U32{+w}:
      Len.cmp_refl(32n, w)

def min_self(+n: U32) -> {U32.min(n, n) == n : U32}:
  %Equal.sym(U32, U32.min(n, n), Bool.pick(U32, U32.is_lt(n, n), n, n), Lane.min_pick(n, n)) :
    {_ == n : U32}
  %Equal.sym(Cmp, U32.cmp(n, n), EQ{}, cmp_self(n)) :
    {Bool.pick(U32, Cmp.is_lt(_), n, n) == n : U32}
  {==}

def count(+n: U32) -> {Slice.slice_count(n, 0, n) == 0 : U32}:
  %Equal.sym(U32, U32.min(n, n), n, min_self(n)) :
    {U32.min(0, U32.sub(n, _)) == 0 : U32}
  %Equal.sym(U32, U32.sub(n, n), 0, Model.sub_self(n)) :
    {U32.min(0, _) == 0 : U32}
  min_self(0)

def zero_copy(aligned: Bool, +src: Tree.Tree<U32>, dst: Tree.Tree<U32>, +at: U32) ->
    {Packed.copy.pick(aligned, 0, src, dst, at, 0) == dst : Tree.Tree<U32>}:
  match aligned:
    case False{}:
      {==}
    case True{}:
      {==}

def empty(+n: U32, +t: Tree.Tree<U32>) -> {Window.suffix(n, t, n) == Bytes.new(0) : Bytes.Bytes}:
  %Equal.sym(U32, U32.sub(n, n), 0, Model.sub_self(n)) : {Window.part(n, t, n, _) == Bytes.new(0) : Bytes.Bytes}
  %Equal.sym(U32, Slice.slice_count(n, 0, n), 0, count(n)) :
    {Bytes.Bytes{_, Tree.reify(U32, Packed.copy(_, t, Packed.alloc(_), U32.min(n, n), 0))} == Bytes.new(0) : Bytes.Bytes}
  %Equal.sym(Tree.Tree<U32>, Packed.copy(0, t, Packed.alloc(0), U32.min(n, n), 0), Packed.alloc(0),
      zero_copy(U32.is_eq(U32.and(U32.min(n, n), 3), 0), t, Packed.alloc(0), U32.min(n, n))) :
    {Bytes.Bytes{0, Tree.reify(U32, _)} == Bytes.new(0) : Bytes.Bytes}
  {==}
