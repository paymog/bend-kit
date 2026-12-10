import Base
import ./random.bend as Rand
import ./bounded-proof.bend as Bound
import ./LAWS.bend as Laws
import ./shuffle-list-proof.bend as S
import ../collections/vec-list-model.bend as M
import ../collections/vec-array-proof.bend as A
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def swap.fields(~T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, +j: U32, +a: T, +b: T,
  +hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d))) ->
  {Rand.shuffle.swap.set(~T, i, j, a, (M.build(T, d, seed, xs), b)) ==
    M.build(T, d, seed, M.write(T, seed, U32.to_nat(j), M.write(T, seed, U32.to_nat(i), xs, b), a)) : Array<T>}:
  +tmp = M.write(T, seed, U32.to_nat(i), xs, b)
  %Equal.sym(Array<T>, Array.set(T, M.build(T, d, seed, xs), i, b), M.build(T, d, seed, tmp), A.set(T, d, seed, xs, i, b, hd, hi)) :
    {Array.set(T, _, j, a) == M.build(T, d, seed, M.write(T, seed, U32.to_nat(j), tmp, a)) : Array<T>}
  A.set(T, d, seed, tmp, j, a, hd, hj)

def swap.actual(~T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, +j: U32,
  +hd: N.lt(d, 32n), +hi: N.lt(U32.to_nat(i), L.pow2(d)), +hj: N.lt(U32.to_nat(j), L.pow2(d))) ->
  {Rand.shuffle.swap(~T, i, j, Array.get(T, M.build(T, d, seed, xs), i)) ==
    M.build(T, d, seed, S.swap(T, seed, U32.to_nat(i), U32.to_nat(j), xs)) : Array<T>}:
  +a = M.at(T, seed, xs, U32.to_nat(i))
  +b = M.at(T, seed, xs, U32.to_nat(j))
  +after = S.swap(T, seed, U32.to_nat(i), U32.to_nat(j), xs)
  %Equal.sym(Array<T> & T, Array.get(T, M.build(T, d, seed, xs), i), (M.build(T, d, seed, xs), a), A.get(T, d, seed, xs, i, hd, hi)) :
    {Rand.shuffle.swap(~T, i, j, _) == M.build(T, d, seed, after) : Array<T>}
  %Equal.sym(Array<T> & T, Array.get(T, M.build(T, d, seed, xs), j), (M.build(T, d, seed, xs), b), A.get(T, d, seed, xs, j, hd, hj)) :
    {Rand.shuffle.swap.set(~T, i, j, a, _) == M.build(T, d, seed, after) : Array<T>}
  swap.fields(~T, d, seed, xs, i, j, a, b, hd, hi, hj)

def ShuffleResult(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +xs: List<&2, T>, -ar: Array<T> & Rand.Rng) -> Type:
  &ys: List<&2, T> -> &r: Rand.Rng ->
  {ar == (M.build(T, d, seed, ys), r) : Array<T> & Rand.Rng} &
  {S.len(T, ys) == S.len(T, xs) : Nat} & {S.mass(~T, ~w, ys) == S.mass(~T, ~w, xs) : Nat}

def result.swap(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +xs: List<&2, T>, +ys: List<&2, T>, -ar: Array<T> & Rand.Rng,
  len: {S.len(T, ys) == S.len(T, xs) : Nat}, mass: {S.mass(~T, ~w, ys) == S.mass(~T, ~w, xs) : Nat},
  rest: ShuffleResult(~T, ~w, d, seed, ys, ar)) -> ShuffleResult(~T, ~w, d, seed, xs, ar):
  (zs, r, actual, l, c) = rest
  (zs, r, actual, Equal.trans(Nat, S.len(T, zs), S.len(T, ys), S.len(T, xs), l, len),
    Equal.trans(Nat, S.mass(~T, ~w, zs), S.mass(~T, ~w, ys), S.mass(~T, ~w, xs), c, mass))

def previous(+i: U32, +p: Nat, +eq: {U32.to_nat(i) == 1n+p : Nat}) -> {U32.to_nat(U32.sub(i, 1)) == p : Nat}:
  +one : N.le(1n, U32.to_nat(i)) =
    (%Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : N.le(1n, _); N.le_add_right(1n, p))
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), Nat.sub(U32.to_nat(i), 1n), L.u32_sub_nat(i, 1, one)) : {_ == p : Nat}
  %Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : {Nat.sub(_, 1n) == p : Nat}
  N.sub_zero(p)

def positive.index(+i: U32, +p: Nat, eq: {U32.to_nat(i) == 1n+p : Nat}) -> N.lt(0n, U32.to_nat(i)):
  %Equal.sym(Nat, U32.to_nat(i), 1n+p, eq) : N.lt(0n, _)
  {==}

def under.previous(+i: U32, +p: Nat, +j: U32, e: {U32.to_nat(i) == 1n+p : Nat},
  back: {U32.to_nat(U32.sub(i, 1)) == p : Nat}, h: N.lt(U32.to_nat(j), U32.to_nat(i))) ->
  N.lt(U32.to_nat(j), 1n+U32.to_nat(U32.sub(i, 1))):
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), p, back) : N.lt(U32.to_nat(j), 1n+_)
  %e : N.lt(U32.to_nat(j), _)
  h

def next.bound(+i: U32, +p: Nat, +r: Rand.Rng, +e: {U32.to_nat(i) == 1n+p : Nat},
  back: {U32.to_nat(U32.sub(i, 1)) == p : Nat}) ->
  N.lt(U32.to_nat(Laws.value(Rand.below(i, r))), 1n+U32.to_nat(U32.sub(i, 1))):
  under.previous(i, p, Laws.value(Rand.below(i, r)), e, back, Bound.below(i, r, positive.index(i, p, e)))

def previous.fits(+i: U32, +p: Nat, +length: Nat, ei: {U32.to_nat(i) == 1n+p : Nat},
  back: {U32.to_nat(U32.sub(i, 1)) == p : Nat}, h: N.lt(U32.to_nat(i), length)) ->
  N.lt(U32.to_nat(U32.sub(i, 1)), length):
  %Equal.sym(Nat, U32.to_nat(U32.sub(i, 1)), p, back) : N.lt(_, length)
  N.lt_trans(p, 1n+p, length, N.lt_succ_self(p), (%ei : N.lt(_, length); h))

def index.length(-T: Data, +r: U32, +xs: List<&2, T>, +ys: List<&2, T>,
  e: {S.len(T, ys) == S.len(T, xs) : Nat}, h: N.lt(U32.to_nat(r), S.len(T, xs))) ->
  N.lt(U32.to_nat(r), S.len(T, ys)):
  %Equal.sym(Nat, S.len(T, ys), S.len(T, xs), e) : N.lt(U32.to_nat(r), _)
  h

def go.trans(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +xs: List<&2, T>, +out: List<&2, T>, +p: Nat, +i: U32, +r: Rand.Rng,
  -a: Array<T>, swap: {a == M.build(T, d, seed, out) : Array<T>},
  len: {S.len(T, out) == S.len(T, xs) : Nat}, mass: {S.mass(~T, ~w, out) == S.mass(~T, ~w, xs) : Nat},
  rest: ShuffleResult(~T, ~w, d, seed, out, Rand.shuffle.go(~T, p, U32.sub(i, 1), M.build(T, d, seed, out), Rand.below(i, r)))) ->
  ShuffleResult(~T, ~w, d, seed, xs, Rand.shuffle.go(~T, p, U32.sub(i, 1), a, Rand.below(i, r))):
  %Equal.sym(Array<T>, a, M.build(T, d, seed, out), swap) :
    ShuffleResult(~T, ~w, d, seed, xs, Rand.shuffle.go(~T, p, U32.sub(i, 1), _, Rand.below(i, r)))
  result.swap(~T, ~w, d, seed, xs, out, Rand.shuffle.go(~T, p, U32.sub(i, 1), M.build(T, d, seed, out), Rand.below(i, r)), len, mass, rest)

def go(~T: Data, ~w: T -> Nat, +k: Nat, +d: Nat, +seed: T, +xs: List<&2, T>, +i: U32, jr: U32 & Rand.Rng,
  +hd: N.lt(d, 32n), +room: N.le(S.len(T, xs), L.pow2(d)), +ei: {U32.to_nat(i) == k : Nat},
  +hi: N.lt(U32.to_nat(i), S.len(T, xs)), jbound: N.lt(U32.to_nat(Laws.value(jr)), 1n+U32.to_nat(i))) ->
  ShuffleResult(~T, ~w, d, seed, xs, Rand.shuffle.go(~T, k, i, M.build(T, d, seed, xs), jr)):
  match k jr:
    case 0n Tuple{j, r}:
      (xs, r, {==}, {==}, {==})
    case 1n+ +p Tuple{+j, +r}:
      +a = U32.to_nat(i)
      +b = U32.to_nat(j)
      +n = S.len(T, xs)
      +cap = L.pow2(d)
      +hj = N.lt_of_lt_of_le(b, 1n+a, n, jbound, N.succ_le_of_lt(a, n, hi))
      +ys = S.swap(T, seed, a, b, xs)
      +l = S.swap.length(T, seed, a, b, xs, hi, hj)
      +yr : N.le(S.len(T, ys), cap) = (%Equal.sym(Nat, S.len(T, ys), n, l) : N.le(_, cap); room)
      +back = previous(i, p, ei)
      +i1 = U32.sub(i, 1)
      go.trans(~T, ~w, d, seed, xs, ys, p, i, r, Rand.shuffle.swap(~T, i, j, Array.get(T, M.build(T, d, seed, xs), i)),
        swap.actual(~T, d, seed, xs, i, j, hd, N.lt_of_lt_of_le(a, n, cap, hi, room), N.lt_of_lt_of_le(b, n, cap, hj, room)),
        l, S.swap.mass(~T, ~w, seed, a, b, xs, hi, hj),
        go(~T, ~w, p, d, seed, ys, i1, Rand.below(i, r), hd, yr, back,
          index.length(T, i1, xs, ys, l, previous.fits(i, p, n, ei, back, hi)), next.bound(i, p, r, ei, back)))
