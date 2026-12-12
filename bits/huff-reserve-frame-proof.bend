import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-pack-proof.bend as Pack
import ./huff-reserve-proof.bend as R

def tree(r: R.Layout) -> A.Tree:
  R.Reserved{t, used} = r
  t

def tag(+base: U32) -> {U32.and(R.pointer(base), 31) == 31 : U32}:
  Pack.length(base, 31, {==})

def decode(+base: U32, in_range: {U32.and(base, B.mask(27)) == base : U32}) ->
    {U32.shrn(R.pointer(base), 5n) == base : U32}:
  Pack.symbol(base, 31, in_range, {==})

def nonzero(+base: U32, h: {R.pointer(base) == 0 : U32}) -> Empty:
  +e = Equal.cong(U32, U32, n => U32.and(n, 31), R.pointer(base), 0, h)
  +bad = Equal.trans(U32, 31, U32.and(R.pointer(base), 31), 0, Equal.sym(U32, U32.and(R.pointer(base), 31), 31, tag(base)), e)
  +b = Equal.cong(U32, Bool, n => U32.is_eq(n, 0), 31, 0, bad)
  N.internal_false_ne_true(b)

def same(+i: U32, +width: U32, +used: U32, +t: A.Tree, e: {U32.is_eq(A.get(t, i), 0) == True{} : Bool}) ->
    {A.get(tree(R.enter(i, width, used, t)), i) == R.pointer(used) : U32}:
  %Equal.sym(Bool, U32.is_eq(A.get(t, i), 0), True{}, e) : {A.get(tree(R.claim(_, i, width, used, t)), i) == R.pointer(used) : U32}
  A.get_set(t, i, R.pointer(used))

def already(+i: U32, +width: U32, +used: U32, +t: A.Tree, e: {U32.is_eq(A.get(t, i), 0) == False{} : Bool}) ->
    {R.enter(i, width, used, t) == R.Reserved{t, used} : R.Layout}:
  %Equal.sym(Bool, U32.is_eq(A.get(t, i), 0), False{}, e) : {R.claim(_, i, width, used, t) == R.Reserved{t, used} : R.Layout}
  {==}

def other(empty: Bool, +d: Nat, +i: U32, +j: U32, +width: U32, +used: U32, +t: A.Tree,
    sh: A.shape(d, t), depth: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), ne: {U32.is_eq(i, j) == False{} : Bool}) ->
    {A.get(tree(R.claim(empty, i, width, used, t)), j) == A.get(t, j) : U32}:
  match empty:
    case True{}:
      A.frame(d, t, i, j, R.pointer(used), sh, depth, hi, hj, ne)
    case False{}:
      {==}

def claim_shape(empty: Bool, +d: Nat, +i: U32, +width: U32, +used: U32, +t: A.Tree, sh: A.shape(d, t)) -> A.shape(d, tree(R.claim(empty, i, width, used, t))):
  match empty:
    case True{}:
      A.set_shape(d, t, i, R.pointer(used), sh)
    case False{}:
      sh
