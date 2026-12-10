import Base
import ./regex.bend as R
import ./capture-array-proof.bend as Ar
import ./capture-same-proof.bend as Same
import ./dfa-array-proof.bend as A
import ../lemmas/array.bend as T
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def filled.shape(xs: List<&2, R.Th>, +depth: Nat, +a: T.Tree<R.Th>, +i: U32, valid: A.Shape(R.Th, depth, a)) ->
    A.Shape(R.Th, depth, Ar.filled(xs, a, i)):
  match xs:
    case Nil{}:
      valid
    case Con{+h, t}:
      filled.shape(t, depth, A.put(R.Th, a, i, h), (i + 1 : U32), A.put.shape(R.Th, depth, a, i, h, valid))

def next.span(+i: U32, +n: Nat, +limit: Nat, into: N.lt(limit, L.pow2(32n)),
    +room: N.le(Nat.add(U32.to_nat(i), 1n+n), limit)) ->
    {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  +m = U32.to_nat(i)
  +after = Same.span.next(m, n, limit, room)
  Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+m, limit, L.pow2(32n),
    N.le_trans(1n+m, Nat.add(1n+m, n), limit, N.le_add_right(1n+m, n), after), into))

# Captures are written upwards; a later in-range write cannot overwrite
# an already filled earlier slot, even in an affine wrapped array.
def earlier(xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +i: U32, +j: U32, +depth: Nat,
    +hd: N.lt(depth, 32n), +into: N.lt(L.pow2(depth), L.pow2(32n)), +shape: A.Shape(R.Th, depth, a),
    +before: N.lt(U32.to_nat(j), U32.to_nat(i)), +room: N.le(Nat.add(U32.to_nat(i), Same.count(xs)), L.pow2(depth))) ->
    {T.read(R.Th, Ar.filled(xs, a, i), j) == T.read(R.Th, a, j) : R.Th}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      +cap = L.pow2(depth)
      +n = U32.to_nat(i)
      +m = U32.to_nat(j)
      +k = Same.count(tail)
      +next = (i + 1 : U32)
      +wrote = A.put(R.Th, a, i, h)
      +at = Same.span.head(n, k, cap, room)
      +step = next.span(i, k, cap, into, room)
      +left : N.lt(m, U32.to_nat(next)) = (%Equal.sym(Nat, U32.to_nat(next), 1n+n, step) : N.lt(m, _);
        N.lt_succ_of_le(m, n, N.le_of_lt(m, n, before)))
      +remain : N.le(Nat.add(U32.to_nat(next), k), cap) = (%Equal.sym(Nat, U32.to_nat(next), 1n+n, step) : N.le(Nat.add(_, k), cap);
        Same.span.next(n, k, cap, room))
      Equal.trans(R.Th, T.read(R.Th, Ar.filled(tail, wrote, next), j), T.read(R.Th, wrote, j), T.read(R.Th, a, j),
        earlier(tail, wrote, next, j, depth, hd, into, A.put.shape(R.Th, depth, a, i, h, shape), left, remain),
        A.put.other(R.Th, depth, a, i, j, h, shape, hd, at, N.lt_trans(m, n, cap, before, at), Word.ne.gt(i, j, Word.u32.lt(j, i, before))))

def default(m: Maybe<&2, R.Th>, init: R.Th) -> R.Th:
  match m:
    case None{}:
      init
    case Some{h}:
      h

def get.result(+xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +i: U32, +k: Nat, +v: R.Th) -> Type:
  {T.read(R.Th, Ar.filled(xs, a, i), Packed.advance(k, i)) == v : R.Th}

def filled.at(xs: List<&2, R.Th>, k: Nat, +v: R.Th, +a: T.Tree<R.Th>, +i: U32, +depth: Nat,
    +hd: N.lt(depth, 32n), +into: N.lt(L.pow2(depth), L.pow2(32n)), +shape: A.Shape(R.Th, depth, a),
    +room: N.le(Nat.add(U32.to_nat(i), Same.count(xs)), L.pow2(depth)), eq: {List.get(&2, R.Th, xs, k) == Some{v} : Maybe<&2, R.Th>},
    fit: N.lt(k, Same.count(xs))) -> get.result(xs, a, i, k, v):
  match xs k:
    case Nil{} +n:
      Empty.absurd(get.result(Nil{}, a, i, n, v), N.lt_zero(n)(fit))
    case Con{+h, +tail} 0n:
      +n = U32.to_nat(i)
      +cap = L.pow2(depth)
      +len = Same.count(tail)
      +next = (i + 1 : U32)
      +step = next.span(i, len, cap, into, room)
      +wrote = A.put(R.Th, a, i, h)
      +before : N.lt(n, U32.to_nat(next)) = (%Equal.sym(Nat, U32.to_nat(next), 1n+n, step) : N.lt(n, _); N.lt_succ_self(n))
      +remain : N.le(Nat.add(U32.to_nat(next), len), cap) = (%Equal.sym(Nat, U32.to_nat(next), 1n+n, step) : N.le(Nat.add(_, len), cap);
        Same.span.next(n, len, cap, room))
      +got = Equal.trans(R.Th, T.read(R.Th, Ar.filled(tail, wrote, next), i), T.read(R.Th, wrote, i), h,
        earlier(tail, wrote, next, i, depth, hd, into, A.put.shape(R.Th, depth, a, i, h, shape), before, remain),
        A.put.same(R.Th, a, i, h))
      Equal.trans(R.Th, T.read(R.Th, Ar.filled(tail, wrote, next), i), h, v, got,
        Equal.cong(Maybe<&2, R.Th>, R.Th, m => default(m, h), Some{h}, Some{v}, eq))
    case Con{+h, +tail} 1n+n:
      +next = (i + 1 : U32)
      +wrote = A.put(R.Th, a, i, h)
      +len = Same.count(tail)
      +cap = L.pow2(depth)
      +step = next.span(i, len, cap, into, room)
      +remain : N.le(Nat.add(U32.to_nat(next), len), cap) = (%Equal.sym(Nat, U32.to_nat(next), 1n+U32.to_nat(i), step) : N.le(Nat.add(_, len), cap);
        Same.span.next(U32.to_nat(i), len, cap, room))
      filled.at(tail, n, v, wrote, next, depth, hd, into, A.put.shape(R.Th, depth, a, i, h, shape), remain, eq, fit)

def back.more(fuel: Nat, +a: T.Tree<R.Th>, +last: U32, +acc: List<&2, R.Th>) ->
    {Ar.read.back(1n+fuel, a, last, acc) == T.read(R.Th, a, Packed.retreat(fuel, last)) <> Ar.read.back(fuel, a, last, acc) : List<&2, R.Th>}:
  match fuel:
    case 0n:
      {==}
    case 1n+n:
      back.more(n, a, (last - 1 : U32), T.read(R.Th, a, last) <> acc)

def end.at(+i: U32, +n: Nat, +cap: Nat, room: N.le(Nat.add(U32.to_nat(i), 1n+n), cap)) ->
    N.lt(Nat.add(n, U32.to_nat(i)), cap):
  +q = U32.to_nat(i)
  +after = Same.span.next(q, n, cap, room)
  +one = N.succ_add(q, n)
  +e = Equal.trans(Nat, Nat.add(1n+q, n), 1n+Nat.add(q, n), 1n+Nat.add(n, q), one,
    Equal.cong(Nat, Nat, p => 1n+p, Nat.add(q, n), Nat.add(n, q), N.add_comm(q, n)))
  N.lt_of_lt_of_le(Nat.add(n, q), 1n+Nat.add(n, q), cap, N.lt_succ_self(Nat.add(n, q)),
    (%e : N.le(_, cap); after))

def back.prepend(+k: Nat, +a: T.Tree<R.Th>, +last: U32, +i: U32, +h: R.Th, +tail: List<&2, R.Th>,
    at: {Packed.retreat(k, last) == i : U32}, head: {T.read(R.Th, a, i) == h : R.Th},
    rest: {Ar.read.back(k, a, last, Nil{}) == tail : List<&2, R.Th>}) ->
    {Ar.read.back(1n+k, a, last, Nil{}) == h <> tail : List<&2, R.Th>}:
  +back = Ar.read.back(k, a, last, Nil{})
  +v = T.read(R.Th, a, Packed.retreat(k, last))
  +get = T.read(R.Th, a, i)
  +one = Equal.trans(R.Th, v, get, h, Equal.cong(U32, R.Th, j => T.read(R.Th, a, j), Packed.retreat(k, last), i, at), head)
  Equal.trans(List<&2, R.Th>, Ar.read.back(1n+k, a, last, Nil{}), v <> back, h <> tail,
    back.more(k, a, last, Nil{}),
    Equal.trans(List<&2, R.Th>, v <> back, h <> back, h <> tail,
      Equal.cong(R.Th, List<&2, R.Th>, x => x <> back, v, h, one),
      Equal.cong(List<&2, R.Th>, List<&2, R.Th>, xs => h <> xs, back, tail, rest)))

def back.filled(xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +prev: U32, +d: Nat,
    +hd: N.lt(d, 32n), +into: N.lt(L.pow2(d), L.pow2(32n)), +shape: A.Shape(R.Th, d, a),
    +room: N.le(Nat.add(U32.to_nat((prev + 1 : U32)), Same.count(xs)), L.pow2(d))) ->
    {Ar.read.back(Same.count(xs), Ar.filled(xs, a, (prev + 1 : U32)), Packed.advance(Same.count(xs), prev), Nil{}) == xs : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +tail}:
      +cap = L.pow2(d)
      +i = (prev + 1 : U32)
      +j = (i + 1 : U32)
      +n = U32.to_nat(i)
      +k = Same.count(tail)
      +last = Packed.advance(k, i)
      +one = A.put(R.Th, a, i, h)
      +out = Ar.filled(tail, one, j)
      +next = next.span(i, k, cap, into, room)
      +rest : N.le(Nat.add(U32.to_nat(j), k), cap) = (%Equal.sym(Nat, U32.to_nat(j), 1n+n, next) : N.le(Nat.add(_, k), cap);
        Same.span.next(n, k, cap, room))
      +at = Packed.retreat_advance(k, i, cap, N.le_of_lt(cap, L.pow2(32n), into), end.at(i, k, cap, room))
      back.prepend(k, out, last, i, h, tail, at, filled.at(h <> tail, 0n, h, a, i, d, hd, into, shape, room, {==}, {==}),
        back.filled(tail, one, i, d, hd, into, A.put.shape(R.Th, d, a, i, h, shape), rest))

def back.move(+a: T.Tree<R.Th>, +i: U32, +k: U32, +n: Nat, +m: Nat, +xs: List<&2, R.Th>,
    size: {n == m : Nat}, idx: {i == k : U32}, proof: {Ar.read.back(m, a, k, Nil{}) == xs : List<&2, R.Th>}) ->
    {Ar.read.back(n, a, i, Nil{}) == xs : List<&2, R.Th>}:
  Equal.trans(List<&2, R.Th>, Ar.read.back(n, a, i, Nil{}), Ar.read.back(m, a, k, Nil{}), xs,
    Equal.trans(List<&2, R.Th>, Ar.read.back(n, a, i, Nil{}), Ar.read.back(m, a, i, Nil{}), Ar.read.back(m, a, k, Nil{}),
      Equal.cong(Nat, List<&2, R.Th>, len => Ar.read.back(len, a, i, Nil{}), n, m, size),
      Equal.cong(U32, List<&2, R.Th>, p => Ar.read.back(m, a, p, Nil{}), i, k, idx)), proof)

def back.zero(xs: List<&2, R.Th>, +a: T.Tree<R.Th>, +count: U32, +prev: U32, +d: Nat,
    hd: N.lt(d, 32n), +into: N.lt(L.pow2(d), L.pow2(32n)), shape: A.Shape(R.Th, d, a),
    +room: N.le(Same.count(xs), L.pow2(d)), +size: {U32.to_nat(count) == Same.count(xs) : Nat},
    +zero: {(prev + 1 : U32) == 0 : U32}) ->
    {Ar.read.back(U32.to_nat(count), Ar.filled(xs, a, 0), (count - 1 : U32), Nil{}) == xs : List<&2, R.Th>}:
  match xs:
    case Nil{}:
      +p = (count - 1 : U32)
      back.move(a, p, p, U32.to_nat(count), 0n, Nil{}, size, {==}, {==})
    case Con{+h, +tail}:
      +cap = L.pow2(d)
      +k = Same.count(tail)
      +i = Packed.advance(k, 0)
      +inside = end.at(0, k, cap, room)
      +exact = Packed.advance_nat(k, 0, cap, N.le_of_lt(cap, L.pow2(32n), into), inside)
      +ix = Equal.trans(Nat, U32.to_nat(i), Nat.add(k, 0n), k, exact, N.add_zero(k))
      +count0 : {U32.to_nat(count) == 1n+U32.to_nat(i) : Nat} = (
        %Equal.sym(Nat, U32.to_nat(i), k, ix) : {U32.to_nat(count) == 1n+_ : Nat}; size)
      +at = Packed.sub_add_one.of(i, count, 1, count0, {==})
      +first = (prev + 1 : U32)
      +back = back.filled(h <> tail, a, prev, d, hd, into, shape,
        (%Equal.sym(U32, first, 0, zero) : N.le(Nat.add(U32.to_nat(_), 1n+k), cap); room))
      +transport = Equal.cong(U32, List<&2, R.Th>, j => Ar.read.back(1n+k, Ar.filled(h <> tail, a, j), Packed.advance(k, j), Nil{}),
        0, first, Equal.sym(U32, first, 0, zero))
      +proof = Equal.trans(List<&2, R.Th>, Ar.read.back(1n+k, Ar.filled(h <> tail, a, 0), i, Nil{}),
        Ar.read.back(1n+k, Ar.filled(h <> tail, a, first), Packed.advance(k, first), Nil{}), h <> tail, transport, back)
      back.move(Ar.filled(h <> tail, a, 0), (count - 1 : U32), i, U32.to_nat(count), 1n+k, h <> tail, size, at, proof)

