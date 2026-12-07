import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

import ./LAWS.bend as Laws

def value(r: Bytes.Bytes & Maybe<&2, U32>) -> Maybe<&2, U32>:
  Laws.val(r)

def get_model(ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32) -> {value(Bytes.get.if(ok, len, Tree.reify(U32, t), i)) == Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(t, i)}, None{}) : Maybe<&2, U32>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Array<U32> & U32, Bytes.peek(Tree.reify(U32, t), i), (Tree.reify(U32, t), Packed.peek(t, i)), Packed.peek_bridge(t, i)) : {value(Bytes.get.some(len, _)) == Some{Packed.peek(t, i)} : Maybe<&2, U32>}
      {==}

def get_set_same.tree(+len: U32, +t: Tree.Tree<U32>, +i: U32, +v: U32, e: {U32.is_lt(i, len) == True{} : Bool}) -> {value(Bytes.get(Bytes.set(Bytes.Bytes{len, Tree.reify(U32, t)}, i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}:
  +et = Equal.sym(Bool, U32.is_lt(i, len), True{}, e)
  %et : {value(Bytes.get(Bytes.set.if(_, len, Tree.reify(U32, t), i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}
  %Equal.sym(Array<U32>, Bytes.poke(Tree.reify(U32, t), i, v), Tree.reify(U32, Packed.poke(t, i, v)), Packed.poke_bridge(t, i, v)) : {value(Bytes.get(Bytes.Bytes{len, _}, i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}
  %et : {value(Bytes.get.if(_, len, Tree.reify(U32, Packed.poke(t, i, v)), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}
  %Packed.poke_same(t, i, v) : {value(Bytes.get.if(True{}, len, Tree.reify(U32, Packed.poke(t, i, v)), i)) == Some{_} : Maybe<&2, U32>}
  get_model(True{}, len, Packed.poke(t, i, v), i)

def get_set_same.snapshot(+len: U32, -a: Array<U32>, +i: U32, +v: U32, e: {U32.is_lt(i, len) == True{} : Bool}, snap: Tree.Snapshot(U32, a)) -> {value(Bytes.get(Bytes.set(Bytes.Bytes{len, a}, i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}:
  match snap:
    case Tuple{+t, Tuple{et, u}}:
      %et : {value(Bytes.get(Bytes.set(Bytes.Bytes{len, _}, i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}
      get_set_same.tree(len, t, i, v, e)

def get_set_same(+len: U32, a: Array<U32>, +i: U32, +v: U32, e: {U32.is_lt(i, len) == True{} : Bool}) -> {value(Bytes.get(Bytes.set(Bytes.Bytes{len, a}, i, v), i)) == Some{Bytes.b8(v)} : Maybe<&2, U32>}:
  get_set_same.snapshot(len, a, i, v, e, Tree.snapshot(U32, a))

def and_left(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

def and_right(+a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, MBool.false_ne_true()(e))

def shape(d: Nat, +t: Tree.Tree<U32>, +n: U32, +h: {Bytes.canonical.go(d, Tree.reify(U32, t), n) == True{} : Bool}) -> Bound.shape(d, Packed.as_bits(t)):
  match d t:
    case 0n Tree.Leaf{w}:
      Unit{}
    case 1n++p Tree.Node{+xs, +ys}:
      +lo = U32.min(n, U32.shln(4, p))
      +left = Bytes.canonical.go(p, Tree.reify(U32, xs), lo)
      +right = Bytes.canonical.go(p, Tree.reify(U32, ys), U32.sub(n, lo))
      (shape(p, xs, lo, and_left(left, right, h)), shape(p, ys, U32.sub(n, lo), and_right(left, right, h)))
    case 0n Tree.Node{xs, ys}:
      Empty.absurd(Bound.shape(0n, Packed.as_bits(t)), MBool.false_ne_true()(h))
    case 1n+p Tree.Leaf{w}:
      Empty.absurd(Bound.shape(1n+p, Packed.as_bits(t)), MBool.false_ne_true()(h))

def capacity_apart(+len: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32,
  ei: {U32.is_lt(i, len) == True{} : Bool}, ej: {U32.is_lt(j, len) == True{} : Bool},
  h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
  bounds: MNat.le(U32.to_nat(len), Nat.mul(Lemmas.pow2(Bytes.depth(Bytes.words(len))), 4n)) & MNat.le(Bytes.depth(Bytes.words(len)), 30n),
  ne: {i != j : U32}) -> Packed.ByteApart<t, i, j>:
  (+hl, hp) = bounds
  +d = Bytes.depth(Bytes.words(len))
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +hi = MNat.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(len), cap, Bound.u32_lt_bound(i, len, ei), hl)
  +hj = MNat.lt_of_lt_of_le(U32.to_nat(j), U32.to_nat(len), cap, Bound.u32_lt_bound(j, len, ej), hl)
  padding = and_right(U32.is_le(len, 4294967292), Bytes.canonical.go(d, Tree.reify(U32, t), len), h)
  Packed.byte_apart_bounded(d, t, i, j, shape(d, t, len, padding), MNat.lt_of_le_of_lt(d, 30n, 32n, hp, {==}), hi, hj, ne)

def get_poke(+ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +v: U32) ->
  {value(Bytes.get.if(ok, len, Bytes.poke(Tree.reify(U32, t), i, v), j)) ==
    Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(Packed.poke(t, i, v), j)}, None{}) : Maybe<&2, U32>}:
  %Equal.sym(Array<U32>, Bytes.poke(Tree.reify(U32, t), i, v), Tree.reify(U32, Packed.poke(t, i, v)), Packed.poke_bridge(t, i, v)) :
    {value(Bytes.get.if(ok, len, _, j)) == Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(Packed.poke(t, i, v), j)}, None{}) : Maybe<&2, U32>}
  get_model(ok, len, Packed.poke(t, i, v), j)

def pick_frame(+ok: Bool, +a: U32, +b: U32, e: {a == b : U32}) ->
  {Bool.pick(Maybe<&2, U32>, ok, Some{a}, None{}) == Bool.pick(Maybe<&2, U32>, ok, Some{b}, None{}) : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, x => Bool.pick(Maybe<&2, U32>, ok, Some{x}, None{}), a, b, e)

def get_frame(+ok: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +v: U32, +ej: {U32.is_lt(j, len) == ok : Bool},
  step: {Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(Packed.poke(t, i, v), j)}, None{}) ==
         Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(t, j)}, None{}) : Maybe<&2, U32>}) ->
  {value(Bytes.get(Bytes.Bytes{len, Bytes.poke(Tree.reify(U32, t), i, v)}, j)) ==
    value(Bytes.get(Bytes.Bytes{len, Tree.reify(U32, t)}, j)) : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_lt(j, len), ok, ej) :
    {value(Bytes.get.if(_, len, Bytes.poke(Tree.reify(U32, t), i, v), j)) == value(Bytes.get.if(_, len, Tree.reify(U32, t), j)) : Maybe<&2, U32>}
  +l = value(Bytes.get.if(ok, len, Bytes.poke(Tree.reify(U32, t), i, v), j))
  +r = value(Bytes.get.if(ok, len, Tree.reify(U32, t), j))
  +p = Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(Packed.poke(t, i, v), j)}, None{})
  +q = Bool.pick(Maybe<&2, U32>, ok, Some{Packed.peek(t, j)}, None{})
  Equal.trans(Maybe<&2, U32>, l, p, r, get_poke(ok, len, t, i, j, v),
    Equal.trans(Maybe<&2, U32>, p, q, r, step, Equal.sym(Maybe<&2, U32>, r, q, get_model(ok, len, t, j))))

def get_set_other.at(si: Bool, gj: Bool, +len: U32, +t: Tree.Tree<U32>, +i: U32, +j: U32, +v: U32,
  ei: {U32.is_lt(i, len) == si : Bool}, +ej: {U32.is_lt(j, len) == gj : Bool},
  h: {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool},
  +limit: Nat, hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)),
  ne: {i != j : U32}) ->
  {value(Bytes.get(Bytes.set.if(si, len, Tree.reify(U32, t), i, v), j)) == value(Bytes.get(Bytes.Bytes{len, Tree.reify(U32, t)}, j)) : Maybe<&2, U32>}:
  match si gj:
    case False{} _:
      {==}
    case True{} False{}:
      get_frame(False{}, len, t, i, j, v, ej, {==})
    case True{} True{}:
      same = Packed.poke_other(t, i, j, v, capacity_apart(len, t, i, j, ei, ej, h, Packed.alloc_capacity(len, limit, hn, hu), ne))
      get_frame(True{}, len, t, i, j, v, ej, pick_frame(True{}, Packed.peek(Packed.poke(t, i, v), j), Packed.peek(t, j), same))

def get_set_other.snapshot(+len: U32, -a: Array<U32>, +i: U32, +j: U32, +v: U32,
  h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat,
  hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)), ne: {i != j : U32},
  snap: Tree.Snapshot(U32, a)) ->
  {value(Bytes.get(Bytes.set(Bytes.Bytes{len, a}, i, v), j)) == value(Bytes.get(Bytes.Bytes{len, a}, j)) : Maybe<&2, U32>}:
  match snap:
    case Tuple{+t, Tuple{+et, u}}:
      htree : {Bytes.canonical(Bytes.Bytes{len, Tree.reify(U32, t)}) == True{} : Bool} =
        (%Equal.sym(Array<U32>, Tree.reify(U32, t), a, et) : {Bytes.canonical(Bytes.Bytes{len, _}) == True{} : Bool}; h)
      proof = get_set_other.at(U32.is_lt(i, len), U32.is_lt(j, len), len, t, i, j, v, {==}, {==}, htree, limit, hn, hu, ne)
      %et : {value(Bytes.get(Bytes.set(Bytes.Bytes{len, _}, i, v), j)) == value(Bytes.get(Bytes.Bytes{len, _}, j)) : Maybe<&2, U32>}
      proof

def get_set_other(+len: U32, a: Array<U32>, +i: U32, +j: U32, +v: U32,
  h: {Bytes.canonical(Bytes.Bytes{len, a}) == True{} : Bool}, +limit: Nat,
  hn: MNat.lt(Nat.add(U32.to_nat(len), 3n), limit), hu: MNat.le(limit, Lemmas.pow2(32n)), ne: {i != j : U32}) ->
  {value(Bytes.get(Bytes.set(Bytes.Bytes{len, a}, i, v), j)) == value(Bytes.get(Bytes.Bytes{len, a}, j)) : Maybe<&2, U32>}:
  get_set_other.snapshot(len, a, i, j, v, h, limit, hn, hu, ne, Tree.snapshot(U32, a))
