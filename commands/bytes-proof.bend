import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/array.bend as Tree
import ../bytes/ops-proof.bend as Ops
import ./model.bend as C

def word_refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), L.u32_is_eq_nat(x, x)) : {_ == True{} : Bool}
  N.is_eq_refl(U32.to_nat(x))

def compare_go(n: Nat, +t: Tree.Tree<U32>, +v: U32, +i: U32) ->
    {B.eq.go(n, True{}, (Tree.reify(U32, t), v), (Tree.reify(U32, t), v), i) ==
      (Tree.reify(U32, t), Tree.reify(U32, t), True{}) : Array<U32> & Array<U32> & Bool}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      +j = U32.add(i, 1)
      %Equal.sym(Bool, U32.is_eq(v, v), True{}, word_refl(v)) :
        {B.eq.go(p, _, Array.get(U32, Tree.reify(U32, t), j), Array.get(U32, Tree.reify(U32, t), j), j) ==
          (Tree.reify(U32, t), Tree.reify(U32, t), True{}) : Array<U32> & Array<U32> & Bool}
      %Tree.tree_get(U32, t, j) : {B.eq.go(p, True{}, _, _, j) ==
        (Tree.reify(U32, t), Tree.reify(U32, t), True{}) : Array<U32> & Array<U32> & Bool}
      compare_go(p, t, Tree.read(U32, t, j), j)

def same_tree(+len: U32, +t: Tree.Tree<U32>) ->
    {C.same(B.Bytes{len, Tree.reify(U32, t)}, B.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool}:
  +n = U32.to_nat(B.words(len))
  %Equal.sym(Bool, U32.is_eq(len, len), True{}, word_refl(len)) :
    {C.same.of(B.eq.len(_, len, Tree.reify(U32, t), len, Tree.reify(U32, t))) == True{} : Bool}
  %Tree.tree_get(U32, t, 0) : {C.same.of(B.eq.fin(len, len, B.eq.go(n, True{}, _, _, 0))) == True{} : Bool}
  %Equal.sym(Array<U32> & Array<U32> & Bool, B.eq.go(n, True{}, (Tree.reify(U32, t), Tree.read(U32, t, 0)), (Tree.reify(U32, t), Tree.read(U32, t, 0)), 0),
    (Tree.reify(U32, t), Tree.reify(U32, t), True{}),
    compare_go(n, t, Tree.read(U32, t, 0), 0)) : {C.same.of(B.eq.fin(len, len, _)) == True{} : Bool}
  {==}

def same_snapshot(+len: U32, -a: Array<U32>, s: Tree.Snapshot(U32, a)) -> {C.same(B.Bytes{len, a}, B.Bytes{len, a}) == True{} : Bool}:
  match s:
    case Tuple{t, Tuple{e, u}}:
      %e : {C.same(B.Bytes{len, _}, B.Bytes{len, _}) == True{} : Bool}
      same_tree(len, t)

def clone_snapshot(+len: U32, -a: Array<U32>, s: Tree.Snapshot(U32, a)) ->
    {B.clone(B.Bytes{len, a}) == (B.Bytes{len, a}, B.Bytes{len, a}) : B.Bytes & B.Bytes}:
  match s:
    case Tuple{+t, Tuple{e, u}}:
      %e : {B.clone(B.Bytes{len, _}) == (B.Bytes{len, _}, B.Bytes{len, _}) : B.Bytes & B.Bytes}
      %Equal.sym(Array<U32> & Array<U32>, Array.clone(U32, Tree.reify(U32, t)), (Tree.reify(U32, t), Tree.reify(U32, t)), Ops.clone_tree(t)) :
        {B.clone.of(len, _) == (B.Bytes{len, Tree.reify(U32, t)}, B.Bytes{len, Tree.reify(U32, t)}) : B.Bytes & B.Bytes}
      {==}

def same(+len: U32, a: Array<U32>) -> {C.same(B.Bytes{len, a}, B.Bytes{len, a}) == True{} : Bool}:
  same_snapshot(len, a, Tree.snapshot(U32, a))

def clone(+len: U32, a: Array<U32>) -> {B.clone(B.Bytes{len, a}) == (B.Bytes{len, a}, B.Bytes{len, a}) : B.Bytes & B.Bytes}:
  clone_snapshot(len, a, Tree.snapshot(U32, a))
