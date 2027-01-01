import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./vec-word-proof.bend as W
import ./vec-list-model.bend as M

def size(-T: Data, d: Nat, +seed: T, +xs: List<&2, T>) ->
    {Array.size(T, M.build(T, d, seed, xs)) == (M.build(T, d, seed, xs), W.cap(d)) : Array<T> & U32}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      -left = M.build(T, p, seed, xs)
      %Equal.sym(Array<T> & U32, Array.size(T, left), (left, W.cap(p)), size(T, p, seed, xs)) :
        {Array.size.node(T, M.build(T, p, seed, M.drop(T, L.pow2(p), xs)), _) == (M.build(T, 1n+p, seed, xs), W.cap(1n+p)) : Array<T> & U32}
      %W.cap_next(p) : {(M.build(T, 1n+p, seed, xs), U32.shl(W.cap(p))) == (M.build(T, 1n+p, seed, xs), _) : Array<T> & U32}
      {==}

def branch(+d: Nat, +i: U32, +b: Bool, +hd: N.lt(1n+d, 32n), e: {U32.is_lt(i, U32.shr(W.cap(1n+d))) == b : Bool}) ->
    {Nat.is_lt(U32.to_nat(i), L.pow2(d)) == b : Bool}:
  +child = N.lt_trans(d, 1n+d, 32n, N.lt_succ_self(d), hd)
  %W.cap_nat(d, child) : {Nat.is_lt(U32.to_nat(i), _) == b : Bool}
  %W.cap_half(d, hd) : {Nat.is_lt(U32.to_nat(i), U32.to_nat(_)) == b : Bool}
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(U32.shr(W.cap(1n+d)))), U32.is_lt(i, U32.shr(W.cap(1n+d))), b,
    Equal.sym(Bool, U32.is_lt(i, U32.shr(W.cap(1n+d))), Nat.is_lt(U32.to_nat(i), U32.to_nat(U32.shr(W.cap(1n+d)))), L.u32_is_lt_nat(i, U32.shr(W.cap(1n+d)))), e)

def right_index(+d: Nat, +i: U32, +hd: N.lt(d, 32n), lo: N.le(L.pow2(d), U32.to_nat(i))) ->
    {U32.to_nat(U32.sub(i, W.cap(d))) == Nat.sub(U32.to_nat(i), L.pow2(d)) : Nat}:
  %W.cap_nat(d, hd) : {U32.to_nat(U32.sub(i, W.cap(d))) == Nat.sub(U32.to_nat(i), _) : Nat}
  L.u32_sub_nat(i, W.cap(d), (%Equal.sym(Nat, U32.to_nat(W.cap(d)), L.pow2(d), W.cap_nat(d, hd)) : N.le(_, U32.to_nat(i)); lo))

def at_right(-T: Data, +seed: T, +xs: List<&2, T>, +i: Nat, +half: Nat, lo: N.le(half, i)) ->
    {M.at(T, seed, M.drop(T, half, xs), Nat.sub(i, half)) == M.at(T, seed, xs, i) : T}:
  %N.add_sub_of_le(half, i, lo) : {M.at(T, seed, M.drop(T, half, xs), Nat.sub(i, half)) == M.at(T, seed, xs, _) : T}
  M.at_drop(T, seed, half, xs, Nat.sub(i, half))

def get_go(-T: Data, d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, b: Bool, +hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d)),
    e: {U32.is_lt(i, U32.shr(W.cap(d))) == b : Bool}) ->
    {Array.get.go(T, M.build(T, d, seed, xs), W.cap(d), i, b) == (M.build(T, d, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}:
  match d b:
    case 0n _:
      %Equal.sym(Nat, U32.to_nat(i), 0n, W.lt_one(U32.to_nat(i), hi)) :
        {Array.get.go(T, M.build(T, 0n, seed, xs), W.cap(0n), i, b) == (M.build(T, 0n, seed, xs), M.at(T, seed, xs, _)) : Array<T> & T}
      {==}
    case 1n+ +p True{}:
      +child = N.lt_trans(p, 1n+p, 32n, N.lt_succ_self(p), hd)
      -left = M.build(T, p, seed, xs)
      -right = M.build(T, p, seed, M.drop(T, L.pow2(p), xs))
      +test = U32.is_lt(i, U32.shr(W.cap(p)))
      %Equal.sym(U32, U32.shr(W.cap(1n+p)), W.cap(p), W.cap_half(p, hd)) :
        {Array.swap.lo(T, right, Array.get.go(T, left, _, i, U32.is_lt(i, U32.shr(_)))) == (M.build(T, 1n+p, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}
      Equal.cong(Array<T> & T, Array<T> & T, r => Array.swap.lo(T, right, r), Array.get.go(T, left, W.cap(p), i, test),
        (left, M.at(T, seed, xs, U32.to_nat(i))), get_go(T, p, seed, xs, i, test, child, branch(p, i, True{}, hd, e), {==}))
    case 1n+ +p False{}:
      +child = N.lt_trans(p, 1n+p, 32n, N.lt_succ_self(p), hd)
      +half = L.pow2(p)
      +tail = M.drop(T, half, xs)
      -left = M.build(T, p, seed, xs)
      -right = M.build(T, p, seed, tail)
      +lo = N.le_of_not_lt(U32.to_nat(i), half, branch(p, i, False{}, hd, e))
      +j = U32.sub(i, W.cap(p))
      +ej = right_index(p, i, child, lo)
      +fit : N.lt(U32.to_nat(j), half) = (%Equal.sym(Nat, U32.to_nat(j), Nat.sub(U32.to_nat(i), half), ej) : N.lt(_, half); M.right_fits(U32.to_nat(i), half, lo, hi))
      +test = U32.is_lt(j, U32.shr(W.cap(p)))
      %Equal.sym(U32, U32.shr(W.cap(1n+p)), W.cap(p), W.cap_half(p, hd)) :
        {Array.swap.hi(T, left, Array.get.go(T, right, _, U32.sub(i, _), U32.is_lt(U32.sub(i, _), U32.shr(_)))) == (M.build(T, 1n+p, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}
      %at_right(T, seed, xs, U32.to_nat(i), half, lo) :
        {Array.swap.hi(T, left, Array.get.go(T, right, W.cap(p), j, test)) == (M.build(T, 1n+p, seed, xs), _) : Array<T> & T}
      %ej : {Array.swap.hi(T, left, Array.get.go(T, right, W.cap(p), j, test)) == (M.build(T, 1n+p, seed, xs), M.at(T, seed, tail, _)) : Array<T> & T}
      Equal.cong(Array<T> & T, Array<T> & T, r => Array.swap.hi(T, left, r), Array.get.go(T, right, W.cap(p), j, test),
        (right, M.at(T, seed, tail, U32.to_nat(j))), get_go(T, p, seed, tail, j, test, child, fit, {==}))

def get(-T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d))) ->
    {Array.get(T, M.build(T, d, seed, xs), i) == (M.build(T, d, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}:
  %Equal.sym(Array<T> & U32, Array.size(T, M.build(T, d, seed, xs)), (M.build(T, d, seed, xs), W.cap(d)), size(T, d, seed, xs)) :
    {Array.get.at(T, i, _) == (M.build(T, d, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}
  %Equal.sym(U32, U32.and(i, U32.sub(W.cap(d), 1)), i, W.unmask(d, i, hi)) :
    {Array.get.go(T, M.build(T, d, seed, xs), W.cap(d), _, U32.is_lt(_, U32.shr(W.cap(d)))) == (M.build(T, d, seed, xs), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}
  get_go(T, d, seed, xs, i, U32.is_lt(i, U32.shr(W.cap(d))), hd, hi, {==})

def at_write_zero(-T: Data, seed: T, xs: List<&2, T>, +v: T) ->
    {M.at(T, seed, M.write(T, seed, 0n, xs, v), 0n) == v : T}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      {==}

def swap_go(-T: Data, d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, +v: T, b: Bool, +hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d)),
    e: {U32.is_lt(i, U32.shr(W.cap(d))) == b : Bool}) ->
    {Array.swap.go(T, M.build(T, d, seed, xs), W.cap(d), i, v, b) == (M.build(T, d, seed, M.write(T, seed, U32.to_nat(i), xs, v)), M.at(T, seed, xs, U32.to_nat(i))) : Array<T> & T}:
  match d b:
    case 0n _:
      %Equal.sym(Nat, U32.to_nat(i), 0n, W.lt_one(U32.to_nat(i), hi)) :
        {Array.swap.go(T, M.build(T, 0n, seed, xs), W.cap(0n), i, v, b) == (M.build(T, 0n, seed, M.write(T, seed, _, xs, v)), M.at(T, seed, xs, _)) : Array<T> & T}
      %Equal.sym(T, M.at(T, seed, M.write(T, seed, 0n, xs, v), 0n), v, at_write_zero(T, seed, xs, v)) :
        {(ALeaf{v}, M.at(T, seed, xs, 0n)) == (ALeaf{_}, M.at(T, seed, xs, 0n)) : Array<T> & T}
      {==}
    case 1n+ +p True{}:
      +child = N.lt_trans(p, 1n+p, 32n, N.lt_succ_self(p), hd)
      +half = L.pow2(p)
      +index = U32.to_nat(i)
      +fit = branch(p, i, True{}, hd, e)
      -left = M.build(T, p, seed, xs)
      +tail = M.drop(T, half, xs)
      -right = M.build(T, p, seed, tail)
      +out = M.write(T, seed, index, xs, v)
      +test = U32.is_lt(i, U32.shr(W.cap(p)))
      +old = M.at(T, seed, xs, index)
      %Equal.sym(U32, U32.shr(W.cap(1n+p)), W.cap(p), W.cap_half(p, hd)) :
        {Array.swap.lo(T, right, Array.swap.go(T, left, _, i, v, U32.is_lt(i, U32.shr(_)))) == (M.build(T, 1n+p, seed, out), old) : Array<T> & T}
      %Equal.sym(List<&2, T>, M.drop(T, half, out), tail, M.write_drop_left(T, seed, half, index, xs, v, fit)) :
        {Array.swap.lo(T, right, Array.swap.go(T, left, W.cap(p), i, v, test)) == (ANode{M.build(T, p, seed, out), M.build(T, p, seed, _)}, old) : Array<T> & T}
      Equal.cong(Array<T> & T, Array<T> & T, r => Array.swap.lo(T, right, r), Array.swap.go(T, left, W.cap(p), i, v, test),
        (M.build(T, p, seed, out), old), swap_go(T, p, seed, xs, i, v, test, child, fit, {==}))
    case 1n+ +p False{}:
      +child = N.lt_trans(p, 1n+p, 32n, N.lt_succ_self(p), hd)
      +half = L.pow2(p)
      +index = U32.to_nat(i)
      +tail = M.drop(T, half, xs)
      -left = M.build(T, p, seed, xs)
      -right = M.build(T, p, seed, tail)
      +lo = N.le_of_not_lt(index, half, branch(p, i, False{}, hd, e))
      +j = U32.sub(i, W.cap(p))
      +ej = right_index(p, i, child, lo)
      +fit : N.lt(U32.to_nat(j), half) = (%Equal.sym(Nat, U32.to_nat(j), Nat.sub(index, half), ej) : N.lt(_, half); M.right_fits(index, half, lo, hi))
      +test = U32.is_lt(j, U32.shr(W.cap(p)))
      +out = M.write(T, seed, index, xs, v)
      +old = M.at(T, seed, xs, index)
      %Equal.sym(U32, U32.shr(W.cap(1n+p)), W.cap(p), W.cap_half(p, hd)) :
        {Array.swap.hi(T, left, Array.swap.go(T, right, _, U32.sub(i, _), v, U32.is_lt(U32.sub(i, _), U32.shr(_)))) == (M.build(T, 1n+p, seed, out), old) : Array<T> & T}
      %Equal.sym(Array<T>, M.build(T, p, seed, out), left, M.build_write_after(T, p, seed, xs, index, v, lo)) :
        {Array.swap.hi(T, left, Array.swap.go(T, right, W.cap(p), j, v, test)) == (ANode{_, M.build(T, p, seed, M.drop(T, half, out))}, old) : Array<T> & T}
      %Equal.sym(List<&2, T>, M.drop(T, half, out), M.write(T, seed, Nat.sub(index, half), tail, v), M.write_drop_ge(T, seed, half, xs, index, v, lo)) :
        {Array.swap.hi(T, left, Array.swap.go(T, right, W.cap(p), j, v, test)) == (ANode{left, M.build(T, p, seed, _)}, old) : Array<T> & T}
      %at_right(T, seed, xs, index, half, lo) :
        {Array.swap.hi(T, left, Array.swap.go(T, right, W.cap(p), j, v, test)) == (ANode{left, M.build(T, p, seed, M.write(T, seed, Nat.sub(index, half), tail, v))}, _) : Array<T> & T}
      %ej : {Array.swap.hi(T, left, Array.swap.go(T, right, W.cap(p), j, v, test)) == (ANode{left, M.build(T, p, seed, M.write(T, seed, _, tail, v))}, M.at(T, seed, tail, _)) : Array<T> & T}
      Equal.cong(Array<T> & T, Array<T> & T, r => Array.swap.hi(T, left, r), Array.swap.go(T, right, W.cap(p), j, v, test),
        (M.build(T, p, seed, M.write(T, seed, U32.to_nat(j), tail, v)), M.at(T, seed, tail, U32.to_nat(j))), swap_go(T, p, seed, tail, j, v, test, child, fit, {==}))

def set(-T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, +v: T, hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d))) ->
    {Array.set(T, M.build(T, d, seed, xs), i, v) == M.build(T, d, seed, M.write(T, seed, U32.to_nat(i), xs, v)) : Array<T>}:
  -out = M.build(T, d, seed, M.write(T, seed, U32.to_nat(i), xs, v))
  %Equal.sym(Array<T> & U32, Array.size(T, M.build(T, d, seed, xs)), (M.build(T, d, seed, xs), W.cap(d)), size(T, d, seed, xs)) :
    {Array.set.fin(T, Array.swap.at(T, i, v, _)) == out : Array<T>}
  %Equal.sym(U32, U32.and(i, U32.sub(W.cap(d), 1)), i, W.unmask(d, i, hi)) :
    {Array.set.fin(T, Array.swap.go(T, M.build(T, d, seed, xs), W.cap(d), _, v, U32.is_lt(_, U32.shr(W.cap(d))))) == out : Array<T>}
  +test = U32.is_lt(i, U32.shr(W.cap(d)))
  Equal.cong(Array<T> & T, Array<T>, r => Array.set.fin(T, r), Array.swap.go(T, M.build(T, d, seed, xs), W.cap(d), i, v, test),
    (out, M.at(T, seed, xs, U32.to_nat(i))), swap_go(T, d, seed, xs, i, v, test, hd, hi, {==}))
