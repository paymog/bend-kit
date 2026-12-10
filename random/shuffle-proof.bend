import Base
import ./LAWS.bend as Laws
import ./random.bend as Rand
import ./bounded-proof.bend as Bound
import ./shuffle-list-proof.bend as S
import ./shuffle-array-proof.bend as A
import ./shuffle-io-proof.bend as IOProof
import ../collections/vec-list-model.bend as M
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def read.full(~T: Data, +k: Nat, +d: Nat, +seed: T, +xs: List<&2, T>, +m: U32,
  hd: N.lt(d, 32n), room: N.le(S.len(T, xs), L.pow2(d)), hi: N.lt(k, S.len(T, xs)),
  index: {U32.to_nat(m) == k : Nat}, len: {S.len(T, xs) == 1n+k : Nat}) ->
  {Rand.shuffle.read(~T, k, Array.get(T, M.build(T, d, seed, xs), m), Nil{}) == xs : List<&2, T>}:
  +pre = IOProof.take(T, 1n+k, xs)
  +e = IOProof.read.model(~T, k, d, seed, xs, m, Nil{}, hd, room, hi, index)
  %Equal.sym(List<&2, T>, Rand.shuffle.read(~T, k, Array.get(T, M.build(T, d, seed, xs), m), Nil{}),
    List.append(&2, T, pre, Nil{}), e) : {_ == xs : List<&2, T>}
  %Equal.sym(List<&2, T>, List.append(&2, T, pre, Nil{}), pre, IOProof.append.nil(T, pre)) : {_ == xs : List<&2, T>}
  %len : {IOProof.take(T, _, xs) == xs : List<&2, T>}
  IOProof.take.all(T, xs)

def fin.model(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +k: Nat, +xs: List<&2, T>, +ys: List<&2, T>, +m: U32, -r: Rand.Rng,
  hd: N.lt(d, 32n), room: N.le(1n+k, L.pow2(d)), +index: {U32.to_nat(m) == k : Nat},
  +len: {S.len(T, ys) == 1n+k : Nat}, mass: {S.mass(~T, ~w, ys) == S.mass(~T, ~w, xs) : Nat}) ->
  {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, (M.build(T, d, seed, ys), r)))) == S.mass(~T, ~w, xs) : Nat}:
  +bound : N.lt(k, S.len(T, ys)) = (%Equal.sym(Nat, S.len(T, ys), 1n+k, len) : N.lt(k, _); N.lt_succ_self(k))
  +fits : N.le(S.len(T, ys), L.pow2(d)) = (%Equal.sym(Nat, S.len(T, ys), 1n+k, len) : N.le(_, L.pow2(d)); room)
  %Equal.sym(Nat, U32.to_nat(m), k, index) :
    {S.mass(~T, ~w, Rand.shuffle.read(~T, _, Array.get(T, M.build(T, d, seed, ys), m), Nil{})) == S.mass(~T, ~w, xs) : Nat}
  %Equal.sym(List<&2, T>, Rand.shuffle.read(~T, k, Array.get(T, M.build(T, d, seed, ys), m), Nil{}), ys,
    read.full(~T, k, d, seed, ys, m, hd, fits, bound, index, len)) : {S.mass(~T, ~w, _) == S.mass(~T, ~w, xs) : Nat}
  mass

def finish(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +k: Nat, +xs: List<&2, T>, +m: U32, -ar: Array<T> & Rand.Rng,
  hd: N.lt(d, 32n), room: N.le(1n+k, L.pow2(d)), index: {U32.to_nat(m) == k : Nat}, elen: {S.len(T, xs) == 1n+k : Nat},
  out: A.ShuffleResult(~T, ~w, d, seed, xs, ar)) ->
  {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, ar))) == S.mass(~T, ~w, xs) : Nat}:
  (+ys, +r, actual, len, mass) = out
  %Equal.sym(Array<T> & Rand.Rng, ar, (M.build(T, d, seed, ys), r), actual) :
    {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, _))) == S.mass(~T, ~w, xs) : Nat}
  fin.model(~T, ~w, d, seed, k, xs, ys, m, r, hd, room, index, Equal.trans(Nat, S.len(T, ys), S.len(T, xs), 1n+k, len, elen), mass)

def begin(~T: Data, ~w: T -> Nat, +d: Nat, +seed: T, +k: Nat, +xs: List<&2, T>, +m: U32, jr: U32 & Rand.Rng,
  +hd: N.lt(d, 32n), +room: N.le(1n+k, L.pow2(d)), +index: {U32.to_nat(m) == k : Nat}, +elen: {S.len(T, xs) == 1n+k : Nat},
  jbound: N.lt(U32.to_nat(Laws.value(jr)), 1n+U32.to_nat(m))) ->
  {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m,
    Rand.shuffle.go(~T, U32.to_nat(m), m, Rand.shuffle.fill(~T, xs, 0, Array.new(T, d, seed)), jr)))) == S.mass(~T, ~w, xs) : Nat}:
  +fit : N.le(S.len(T, xs), L.pow2(d)) = (%Equal.sym(Nat, S.len(T, xs), 1n+k, elen) : N.le(_, L.pow2(d)); room)
  +hi : N.lt(U32.to_nat(m), S.len(T, xs)) =
    (%Equal.sym(Nat, U32.to_nat(m), k, index) : N.lt(_, S.len(T, xs)); %Equal.sym(Nat, S.len(T, xs), 1n+k, elen) : N.lt(k, _); N.lt_succ_self(k))
  -a0 = Array.new(T, d, seed)
  -a1 = M.build(T, d, seed, Nil{})
  -a2 = M.build(T, d, seed, xs)
  %Equal.sym(Nat, U32.to_nat(m), k, index) :
    {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, Rand.shuffle.go(~T, _, m, Rand.shuffle.fill(~T, xs, 0, a0), jr)))) == S.mass(~T, ~w, xs) : Nat}
  %Equal.sym(Array<T>, a0, a1, IOProof.array.fresh(T, d, seed)) :
    {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, Rand.shuffle.go(~T, k, m, Rand.shuffle.fill(~T, xs, 0, _), jr)))) == S.mass(~T, ~w, xs) : Nat}
  %Equal.sym(Array<T>, Rand.shuffle.fill(~T, xs, 0, a1), a2, IOProof.fill(~T, xs, d, seed, Nil{}, 0, hd, {==}, fit)) :
    {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, m, Rand.shuffle.go(~T, k, m, _, jr)))) == S.mass(~T, ~w, xs) : Nat}
  finish(~T, ~w, d, seed, k, xs, m, Rand.shuffle.go(~T, k, m, a2, jr), hd, room, index, elen,
    A.go(~T, ~w, k, d, seed, xs, m, jr, hd, fit, index, hi, jbound))

def nonempty(~T: Data, ~w: T -> Nat, +d: Nat, +h: T, +tail: List<&2, T>, +r: Rand.Rng,
  +hd: N.lt(d, 32n), +room: N.le(1n+S.len(T, tail), L.pow2(d))) ->
  {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle.fin(~T, U32.sub(U32.from_nat(1n+S.len(T, tail)), 1),
    Rand.shuffle.go(~T, U32.to_nat(U32.sub(U32.from_nat(1n+S.len(T, tail)), 1)), U32.sub(U32.from_nat(1n+S.len(T, tail)), 1),
      Rand.shuffle.fill(~T, h <> tail, 0, Array.new(T, d, h)), Rand.below(U32.add(U32.sub(U32.from_nat(1n+S.len(T, tail)), 1), 1), r))))) ==
    S.mass(~T, ~w, h <> tail) : Nat}:
  +k = S.len(T, tail)
  +wide = N.lt_of_le_of_lt(1n+k, L.pow2(d), L.pow2(32n), room, IOProof.cap.width(d, hd))
  +n = U32.from_nat(1n+k)
  +m = U32.sub(n, 1)
  +e = A.previous(n, k, L.u32_to_from_nat(1n+k, wide))
  +succ = IOProof.limit.from.index(m, k, L.pow2(32n), e, wide)
  +step = IOProof.word.next(m, succ)
  +p = A.positive.index(U32.add(m, 1), k, Equal.trans(Nat, U32.to_nat(U32.add(m, 1)), 1n+U32.to_nat(m), 1n+k, step,
    Equal.cong(Nat, Nat, n => 1n+n, U32.to_nat(m), k, e)))
  -jr = Rand.below(U32.add(m, 1), r)
  +b : N.lt(U32.to_nat(Laws.value(jr)), 1n+U32.to_nat(m)) = (%step : N.lt(U32.to_nat(Laws.value(jr)), _); Bound.below(U32.add(m, 1), r, p))
  begin(~T, ~w, d, h, k, h <> tail, m, Rand.below(U32.add(m, 1), r), hd, room, e, {==}, b)

def permutation(~T: Data, ~w: T -> Nat, +xs: List<&2, T>, +r: Rand.Rng,
  width: N.lt(Laws.shuffle.depth(T, xs), 32n), fits: N.le(S.len(T, xs), L.pow2(Laws.shuffle.depth(T, xs)))) ->
  {S.mass(~T, ~w, Laws.shuffled(T, Rand.shuffle(~T, xs, r))) == S.mass(~T, ~w, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      nonempty(~T, ~w, Laws.shuffle.depth(T, h <> tail), h, tail, r, width, fits)
