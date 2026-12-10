import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./vec.bend as V
import ./vec-list-model.bend as M
import ./vec-array-proof.bend as A
import ./LAWS.bend as Laws

def test(+i: U32, +n: U32, +b: Bool, eq: {U32.is_lt(i, n) == b : Bool}) -> {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == b : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), U32.is_lt(i, n), b,
    Equal.sym(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), L.u32_is_lt_nat(i, n)), eq)

def get_case(~T: Data, b: Bool, +d: Nat, +seed: T, +xs: List<&2, T>, +n: U32, +i: U32, hd: N.lt(d, 32n), len: N.le(U32.to_nat(n), L.pow2(d)),
    +e: {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == b : Bool}) ->
    {V.Vec.get.if(~T, b, n, M.build(T, d, seed, xs), i) == (V.Vec{n, M.build(T, d, seed, xs)}, Laws.vec_model_get(T, U32.to_nat(n), seed, xs, U32.to_nat(i))) : V.Vec<T> & Maybe<&2, T>}:
  match b:
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), False{}, e) :
        {(V.Vec{n, M.build(T, d, seed, xs)}, None{}) == (V.Vec{n, M.build(T, d, seed, xs)}, Bool.pick(Maybe<&2, T>, _, Some{M.at(T, seed, xs, U32.to_nat(i))}, None{})) : V.Vec<T> & Maybe<&2, T>}
      {==}
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), True{}, e) :
        {V.Vec.get.fin(~T, n, Array.get(T, M.build(T, d, seed, xs), i)) == (V.Vec{n, M.build(T, d, seed, xs)}, Bool.pick(Maybe<&2, T>, _, Some{M.at(T, seed, xs, U32.to_nat(i))}, None{})) : V.Vec<T> & Maybe<&2, T>}
      Equal.cong(Array<T> & T, V.Vec<T> & Maybe<&2, T>, r => V.Vec.get.fin(~T, n, r), Array.get(T, M.build(T, d, seed, xs), i),
        (M.build(T, d, seed, xs), M.at(T, seed, xs, U32.to_nat(i))), A.get(T, d, seed, xs, i, hd, N.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n), L.pow2(d), e, len)))

def get(~T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +n: U32, +i: U32, hd: N.lt(d, 32n), len: N.le(U32.to_nat(n), L.pow2(d))) ->
    {V.Vec.get(~T, V.Vec{n, M.build(T, d, seed, xs)}, i) == (V.Vec{n, M.build(T, d, seed, xs)}, Laws.vec_model_get(T, U32.to_nat(n), seed, xs, U32.to_nat(i))) : V.Vec<T> & Maybe<&2, T>}:
  get_case(~T, U32.is_lt(i, n), d, seed, xs, n, i, hd, len, test(i, n, U32.is_lt(i, n), {==}))

def set_case(~T: Data, b: Bool, +d: Nat, +seed: T, +xs: List<&2, T>, +n: U32, +i: U32, +v: T, hd: N.lt(d, 32n), len: N.le(U32.to_nat(n), L.pow2(d)),
    +e: {Nat.is_lt(U32.to_nat(i), U32.to_nat(n)) == b : Bool}) ->
    {V.Vec.set.if(~T, b, n, M.build(T, d, seed, xs), i, v) == V.Vec{n, M.build(T, d, seed, Laws.vec_model_set(T, U32.to_nat(n), seed, xs, U32.to_nat(i), v))} : V.Vec<T>}:
  match b:
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), False{}, e) :
        {V.Vec{n, M.build(T, d, seed, xs)} == V.Vec{n, M.build(T, d, seed, Bool.pick(List<&2, T>, _, M.write(T, seed, U32.to_nat(i), xs, v), xs))} : V.Vec<T>}
      {==}
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), True{}, e) :
        {V.Vec{n, Array.set(T, M.build(T, d, seed, xs), i, v)} == V.Vec{n, M.build(T, d, seed, Bool.pick(List<&2, T>, _, M.write(T, seed, U32.to_nat(i), xs, v), xs))} : V.Vec<T>}
      Equal.cong(Array<T>, V.Vec<T>, x => V.Vec{n, x}, Array.set(T, M.build(T, d, seed, xs), i, v),
        M.build(T, d, seed, M.write(T, seed, U32.to_nat(i), xs, v)), A.set(T, d, seed, xs, i, v, hd, N.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n), L.pow2(d), e, len)))

def set(~T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +n: U32, +i: U32, +v: T, hd: N.lt(d, 32n), len: N.le(U32.to_nat(n), L.pow2(d))) ->
    {V.Vec.set(~T, V.Vec{n, M.build(T, d, seed, xs)}, i, v) == V.Vec{n, M.build(T, d, seed, Laws.vec_model_set(T, U32.to_nat(n), seed, xs, U32.to_nat(i), v))} : V.Vec<T>}:
  set_case(~T, U32.is_lt(i, n), d, seed, xs, n, i, v, hd, len, test(i, n, U32.is_lt(i, n), {==}))

def Laws.vec_get_after_set(T, d, seed, xs, n, i, j, v, depth, len):
  +out = Laws.vec_model_set(T, U32.to_nat(n), seed, xs, U32.to_nat(i), v)
  %Equal.sym(V.Vec<T>, V.Vec.set(~T, V.Vec{n, M.build(T, d, seed, xs)}, i, v), V.Vec{n, M.build(T, d, seed, out)}, set(~T, d, seed, xs, n, i, v, depth, len)) :
    {V.Vec.get(~T, _, j) == (V.Vec{n, M.build(T, d, seed, out)}, Laws.vec_model_get(T, U32.to_nat(n), seed, out, U32.to_nat(j))) : V.Vec<T> & Maybe<&2, T>}
  get(~T, d, seed, out, n, j, depth, len)
