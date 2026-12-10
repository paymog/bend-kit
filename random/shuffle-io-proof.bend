import Base
import ./random.bend as Rand
import ./shuffle-list-proof.bend as S
import ../collections/vec-list-model.bend as M
import ../collections/vec-array-proof.bend as A
import ../collections/vec-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def cap.width(+d: Nat, hd: N.lt(d, 32n)) -> N.lt(L.pow2(d), L.pow2(32n)):
  %W.cap_nat(d, hd) : N.lt(_, L.pow2(32n))
  L.u32_to_nat_lt(W.cap(d))

def word.next(+i: U32, fits: N.lt(1n+U32.to_nat(i), L.pow2(32n))) ->
  {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  %Equal.sym(U32, U32.add(i, 1), U32.inc(i), L.u32_add_one(i)) : {U32.to_nat(_) == 1n+U32.to_nat(i) : Nat}
  L.u32_inc_nat(i, fits)

def array.fresh(-T: Data, +d: Nat, +seed: T) -> {Array.new(T, d, seed) == M.build(T, d, seed, Nil{}) : Array<T>}:
  match d:
    case 0n:
      {==}
    case 1n+ +p:
      %Equal.sym(List<&2, T>, M.drop(T, L.pow2(p), Nil{}), Nil{}, M.drop_nil(T, L.pow2(p))) :
        {ANode{Array.new(T, p, seed), Array.new(T, p, seed)} == ANode{M.build(T, p, seed, Nil{}), M.build(T, p, seed, _)} : Array<T>}
      +child = array.fresh(T, p, seed)
      -a = Array.new(T, p, seed)
      -b = M.build(T, p, seed, Nil{})
      Equal.trans(Array<T>, ANode{a, a}, ANode{a, b}, ANode{b, b},
        Equal.cong(Array<T>, Array<T>, x => ANode{a, x}, a, b, child),
        Equal.cong(Array<T>, Array<T>, x => ANode{x, b}, a, b, child))

def snoc(-T: Data, xs: List<&2, T>, x: T) -> List<&2, T>:
  List.append(&2, T, xs, x <> Nil{})

def snoc.length(-T: Data, +xs: List<&2, T>, +x: T) -> {S.len(T, snoc(T, xs, x)) == 1n+S.len(T, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case y <> tail:
      Equal.cong(Nat, Nat, n => 1n+n, S.len(T, snoc(T, tail, x)), 1n+S.len(T, tail), snoc.length(T, tail, x))

def snoc.append(-T: Data, +pre: List<&2, T>, +x: T, +xs: List<&2, T>) ->
  {List.append(&2, T, snoc(T, pre, x), xs) == List.append(&2, T, pre, x <> xs) : List<&2, T>}:
  match pre:
    case Nil{}:
      {==}
    case +h <> +tail:
      Equal.cong(List<&2, T>, List<&2, T>, t => h <> t,
        List.append(&2, T, snoc(T, tail, x), xs), List.append(&2, T, tail, x <> xs), snoc.append(T, tail, x, xs))

def snoc.write(-T: Data, +seed: T, +pre: List<&2, T>, +x: T) ->
  {M.write(T, seed, S.len(T, pre), pre, x) == snoc(T, pre, x) : List<&2, T>}:
  match pre:
    case Nil{}:
      {==}
    case +h <> +tail:
      Equal.cong(List<&2, T>, List<&2, T>, t => h <> t, M.write(T, seed, S.len(T, tail), tail, x), snoc(T, tail, x), snoc.write(T, seed, tail, x))

def snoc.set(-T: Data, +seed: T, +d: Nat, +pre: List<&2, T>, +x: T, +i: U32,
  hd: N.lt(d, 32n), hi: N.lt(U32.to_nat(i), L.pow2(d)), e: {U32.to_nat(i) == S.len(T, pre) : Nat}) ->
  {Array.set(T, M.build(T, d, seed, pre), i, x) == M.build(T, d, seed, snoc(T, pre, x)) : Array<T>}:
  -a = M.build(T, d, seed, pre)
  -b = M.build(T, d, seed, M.write(T, seed, U32.to_nat(i), pre, x))
  Equal.trans(Array<T>, Array.set(T, a, i, x), b, M.build(T, d, seed, snoc(T, pre, x)), A.set(T, d, seed, pre, i, x, hd, hi),
    (%Equal.sym(Nat, U32.to_nat(i), S.len(T, pre), e) : {M.build(T, d, seed, M.write(T, seed, _, pre, x)) == M.build(T, d, seed, snoc(T, pre, x)) : Array<T>};
     Equal.cong(List<&2, T>, Array<T>, p => M.build(T, d, seed, p), M.write(T, seed, S.len(T, pre), pre, x), snoc(T, pre, x), snoc.write(T, seed, pre, x))))

def fill.step(~T: Data, +d: Nat, +seed: T, +pre: List<&2, T>, +x: T, +tail: List<&2, T>, +i: U32,
  set: {Array.set(T, M.build(T, d, seed, pre), i, x) == M.build(T, d, seed, snoc(T, pre, x)) : Array<T>},
  rest: {Rand.shuffle.fill(~T, tail, U32.add(i, 1), M.build(T, d, seed, snoc(T, pre, x))) ==
    M.build(T, d, seed, List.append(&2, T, snoc(T, pre, x), tail)) : Array<T>}) ->
  {Rand.shuffle.fill(~T, x <> tail, i, M.build(T, d, seed, pre)) == M.build(T, d, seed, List.append(&2, T, pre, x <> tail)) : Array<T>}:
  %Equal.sym(Array<T>, Array.set(T, M.build(T, d, seed, pre), i, x), M.build(T, d, seed, snoc(T, pre, x)), set) :
    {Rand.shuffle.fill(~T, tail, U32.add(i, 1), _) == M.build(T, d, seed, List.append(&2, T, pre, x <> tail)) : Array<T>}
  %snoc.append(T, pre, x, tail) :
    {Rand.shuffle.fill(~T, tail, U32.add(i, 1), M.build(T, d, seed, snoc(T, pre, x))) == M.build(T, d, seed, _) : Array<T>}
  rest

def limit.from.index(+i: U32, +k: Nat, +limit: Nat, e: {U32.to_nat(i) == k : Nat}, h: N.lt(1n+k, limit)) -> N.lt(1n+U32.to_nat(i), limit):
  %Equal.sym(Nat, U32.to_nat(i), k, e) : N.lt(1n+_, limit)
  h

def next.index(+i: U32, +n: Nat, +cap: Nat, +eq: {U32.to_nat(i) == n : Nat},
  fit: N.le(1n+n, cap), width: N.lt(cap, L.pow2(32n))) -> {U32.to_nat(U32.add(i, 1)) == 1n+n : Nat}:
  +b : N.lt(1n+U32.to_nat(i), L.pow2(32n)) =
    limit.from.index(i, n, L.pow2(32n), eq, N.lt_of_le_of_lt(1n+n, cap, L.pow2(32n), fit, width))
  Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), 1n+n, word.next(i, b),
    Equal.cong(Nat, Nat, k => 1n+k, U32.to_nat(i), n, eq))

def append.nil(-T: Data, +xs: List<&2, T>) -> {List.append(&2, T, xs, Nil{}) == xs : List<&2, T>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +tail:
      Equal.cong(List<&2, T>, List<&2, T>, l => x <> l, List.append(&2, T, tail, Nil{}), tail, append.nil(T, tail))

def fill(~T: Data, xs: List<&2, T>, +d: Nat, +seed: T, +pre: List<&2, T>, +i: U32,
  +hd: N.lt(d, 32n), +ei: {U32.to_nat(i) == S.len(T, pre) : Nat},
  fit: N.le(Nat.add(S.len(T, pre), S.len(T, xs)), L.pow2(d))) ->
  {Rand.shuffle.fill(~T, xs, i, M.build(T, d, seed, pre)) == M.build(T, d, seed, List.append(&2, T, pre, xs)) : Array<T>}:
  match xs:
    case Nil{}:
      Equal.cong(List<&2, T>, Array<T>, l => M.build(T, d, seed, l), pre, List.append(&2, T, pre, Nil{}),
        Equal.sym(List<&2, T>, List.append(&2, T, pre, Nil{}), pre, append.nil(T, pre)))
    case +x <> +tail:
      +n = S.len(T, pre)
      +k = S.len(T, tail)
      +cap = L.pow2(d)
      +pre1 = snoc(T, pre, x)
      +total : N.le(1n+Nat.add(n, k), cap) = (%N.add_succ(n, k) : N.le(_, cap); fit)
      +h = N.le_trans(1n+n, 1n+Nat.add(n, k), cap, N.succ_le_succ(n, Nat.add(n, k), N.le_add_right(n, k)), total)
      +hi : N.lt(U32.to_nat(i), cap) =
        (%Equal.sym(Nat, U32.to_nat(i), n, ei) : N.lt(_, cap); N.lt_of_lt_of_le(n, 1n+n, cap, N.lt_succ_self(n), h))
      +len = snoc.length(T, pre, x)
      +fit1 : N.le(Nat.add(S.len(T, pre1), k), cap) =
        (%Equal.sym(Nat, S.len(T, pre1), 1n+n, len) : N.le(Nat.add(_, k), cap); total)
      +ei1 = Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+n, S.len(T, pre1), next.index(i, n, cap, ei, h, cap.width(d, hd)),
        Equal.sym(Nat, S.len(T, pre1), 1n+n, len))
      fill.step(~T, d, seed, pre, x, tail, i, snoc.set(T, seed, d, pre, x, i, hd, hi, ei),
        fill(~T, tail, d, seed, pre1, U32.add(i, 1), hd, ei1, fit1))

def take(-T: Data, n: Nat, xs: List<&2, T>) -> List<&2, T>:
  match n xs:
    case 0n _:
      Nil{}
    case 1n+k Nil{}:
      Nil{}
    case 1n+k Con{x, tail}:
      x <> take(T, k, tail)

def take.last(-T: Data, k: Nat, +seed: T, +xs: List<&2, T>, +acc: List<&2, T>, h: N.lt(k, S.len(T, xs))) ->
  {List.append(&2, T, take(T, 1n+k, xs), acc) ==
    List.append(&2, T, take(T, k, xs), M.at(T, seed, xs, k) <> acc) : List<&2, T>}:
  match k xs:
    case _ Nil{}:
      Empty.absurd({List.append(&2, T, take(T, 1n+k, Nil{}), acc) ==
        List.append(&2, T, take(T, k, Nil{}), M.at(T, seed, Nil{}, k) <> acc) : List<&2, T>}, N.lt_zero(k)(h))
    case 0n Con{x, tail}:
      {==}
    case 1n+ +p Con{+x, +tail}:
      Equal.cong(List<&2, T>, List<&2, T>, l => x <> l,
        List.append(&2, T, take(T, 1n+p, tail), acc), List.append(&2, T, take(T, p, tail), M.at(T, seed, tail, p) <> acc),
        take.last(T, p, seed, tail, acc, N.lt_of_succ_lt_succ(p, S.len(T, tail), h)))

def take.all(-T: Data, +xs: List<&2, T>) -> {take(T, S.len(T, xs), xs) == xs : List<&2, T>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +tail:
      Equal.cong(List<&2, T>, List<&2, T>, l => x <> l, take(T, S.len(T, tail), tail), tail, take.all(T, tail))

def read.get(-T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +k: Nat, +j: U32,
  hd: N.lt(d, 32n), room: N.le(S.len(T, xs), L.pow2(d)), hk: N.lt(k, S.len(T, xs)), +eq: {U32.to_nat(j) == k : Nat}) ->
  {Array.get(T, M.build(T, d, seed, xs), j) == (M.build(T, d, seed, xs), M.at(T, seed, xs, k)) : Array<T> & T}:
  +cap = L.pow2(d)
  +fit : N.lt(U32.to_nat(j), cap) =
    (%Equal.sym(Nat, U32.to_nat(j), k, eq) : N.lt(_, cap); N.lt_of_lt_of_le(k, S.len(T, xs), cap, hk, room))
  -a = M.build(T, d, seed, xs)
  Equal.trans(Array<T> & T, Array.get(T, a, j), (a, M.at(T, seed, xs, U32.to_nat(j))), (a, M.at(T, seed, xs, k)),
    A.get(T, d, seed, xs, j, hd, fit), Equal.cong(Nat, Array<T> & T, i => (M.build(T, d, seed, xs), M.at(T, seed, xs, i)), U32.to_nat(j), k, eq))

def read.step(~T: Data, +d: Nat, +seed: T, +xs: List<&2, T>, +p: Nat, +j: U32, +acc: List<&2, T>,
  actual: {Array.get(T, M.build(T, d, seed, xs), j) == (M.build(T, d, seed, xs), M.at(T, seed, xs, 1n+p)) : Array<T> & T},
  hi: N.lt(1n+p, S.len(T, xs)),
  rest: {Rand.shuffle.read(~T, p, Array.get(T, M.build(T, d, seed, xs), U32.from_nat(p)), M.at(T, seed, xs, 1n+p) <> acc) ==
    List.append(&2, T, take(T, 1n+p, xs), M.at(T, seed, xs, 1n+p) <> acc) : List<&2, T>}) ->
  {Rand.shuffle.read(~T, 1n+p, Array.get(T, M.build(T, d, seed, xs), j), acc) == List.append(&2, T, take(T, 2n+p, xs), acc) : List<&2, T>}:
  -a = M.build(T, d, seed, xs)
  +x = M.at(T, seed, xs, 1n+p)
  %Equal.sym(Array<T> & T, Array.get(T, a, j), (a, x), actual) :
    {Rand.shuffle.read(~T, 1n+p, _, acc) == List.append(&2, T, take(T, 2n+p, xs), acc) : List<&2, T>}
  +full = List.append(&2, T, take(T, 2n+p, xs), acc)
  +prefix = List.append(&2, T, take(T, 1n+p, xs), x <> acc)
  Equal.trans(List<&2, T>, Rand.shuffle.read(~T, p, Array.get(T, a, U32.from_nat(p)), x <> acc), prefix, full,
    rest, Equal.sym(List<&2, T>, full, prefix, take.last(T, 1n+p, seed, xs, acc, hi)))

def read.model(~T: Data, +k: Nat, +d: Nat, +seed: T, +xs: List<&2, T>, +j: U32, +acc: List<&2, T>,
  +hd: N.lt(d, 32n), +room: N.le(S.len(T, xs), L.pow2(d)), +hk: N.lt(k, S.len(T, xs)), eq: {U32.to_nat(j) == k : Nat}) ->
  {Rand.shuffle.read(~T, k, Array.get(T, M.build(T, d, seed, xs), j), acc) == List.append(&2, T, take(T, 1n+k, xs), acc) : List<&2, T>}:
  match k:
    case 0n:
      -a = M.build(T, d, seed, xs)
      +x = M.at(T, seed, xs, 0n)
      %Equal.sym(Array<T> & T, Array.get(T, a, j), (a, x), read.get(T, d, seed, xs, 0n, j, hd, room, hk, eq)) :
        {Rand.shuffle.read(~T, 0n, _, acc) == List.append(&2, T, take(T, 1n, xs), acc) : List<&2, T>}
      Equal.sym(List<&2, T>, List.append(&2, T, take(T, 1n, xs), acc), x <> acc, take.last(T, 0n, seed, xs, acc, hk))
    case 1n+ +p:
      +h = N.lt_trans(p, 1n+p, S.len(T, xs), N.lt_succ_self(p), hk)
      +fit = N.lt_of_lt_of_le(p, S.len(T, xs), L.pow2(d), h, room)
      +bit = L.u32_to_from_nat(p, N.lt_trans(p, L.pow2(d), L.pow2(32n), fit, cap.width(d, hd)))
      read.step(~T, d, seed, xs, p, j, acc, read.get(T, d, seed, xs, 1n+p, j, hd, room, hk, eq), hk,
        read.model(~T, p, d, seed, xs, U32.from_nat(p), M.at(T, seed, xs, 1n+p) <> acc, hd, room, h, bit))