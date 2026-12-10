import Base
import ./regex.bend as R
import ../bytes/append-proof.bend as Packed
import ../encoding/utf8-arithmetic-proof.bend as Word
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def Suffix(+old: List<&2, R.Th>, +tail: List<&2, R.Th>, +offset: Nat) -> Data:
  {List.drop(&2, R.Th, old, offset) == tail : List<&2, R.Th>}

def suffix.zero(xs: List<&2, R.Th>) -> Suffix(xs, xs, 0n):
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def get.drop(xs: List<&2, R.Th>, n: Nat) ->
    {List.get(&2, R.Th, xs, n) == List.get(&2, R.Th, List.drop(&2, R.Th, xs, n), 0n) : Maybe<&2, R.Th>}:
  match xs n:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+j:
      get.drop(t, j)

def drop.succ(xs: List<&2, R.Th>, n: Nat) ->
    {List.drop(&2, R.Th, xs, 1n+n) == List.drop(&2, R.Th, List.drop(&2, R.Th, xs, n), 1n) : List<&2, R.Th>}:
  match xs n:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+j:
      drop.succ(t, j)

def suffix.head(+old: List<&2, R.Th>, +h: R.Th, +t: List<&2, R.Th>, +n: Nat, suffix: Suffix(old, h <> t, n)) ->
    {List.get(&2, R.Th, old, n) == Some{h} : Maybe<&2, R.Th>}:
  %suffix : {List.get(&2, R.Th, old, n) == List.get(&2, R.Th, _, 0n) : Maybe<&2, R.Th>}
  get.drop(old, n)

def suffix.next(+old: List<&2, R.Th>, +h: R.Th, +t: List<&2, R.Th>, +n: Nat, suffix: Suffix(old, h <> t, n)) -> Suffix(old, t, 1n+n):
  %suffix.zero(t) : {List.drop(&2, R.Th, old, 1n+n) == _ : List<&2, R.Th>}
  %suffix : {List.drop(&2, R.Th, old, 1n+n) == List.drop(&2, R.Th, _, 1n) : List<&2, R.Th>}
  drop.succ(old, n)

def span.next(+n: Nat, +tail: Nat, +limit: Nat, bound: N.le(Nat.add(n, 1n+tail), limit)) -> N.le(Nat.add(1n+n, tail), limit):
  %Equal.sym(Nat, Nat.add(1n+n, tail), 1n+Nat.add(n, tail), N.succ_add(n, tail)) : N.le(_, limit)
  %N.add_succ(n, tail) : N.le(_, limit)
  bound

def span.head(+n: Nat, +tail: Nat, +limit: Nat, span: N.le(Nat.add(n, 1n+tail), limit)) -> N.lt(n, limit):
  +span0 = span.next(n, tail, limit, span)
  N.lt_of_lt_of_le(n, 1n+n, limit, N.lt_succ_self(n), N.le_trans(1n+n, Nat.add(1n+n, tail), limit, N.le_add_right(1n+n, tail), span0))

def capture.at(+i: U32, +pc: U32, +caps: List<&2, Maybe<&2, U32>>, +old: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>,
    not.seed: {U32.is_eq(i, R.seed.id()) == False{} : Bool}, at: {List.get(&2, R.Th, old, U32.to_nat(i)) == Some{R.Th{pc, caps}} : Maybe<&2, R.Th>}) ->
    {R.caps.of(i, old, init) == caps : List<&2, Maybe<&2, U32>>}:
  %Equal.sym(Bool, U32.is_eq(i, R.seed.id()), False{}, not.seed) :
    {R.caps.of.if(_, i, old, init) == caps : List<&2, Maybe<&2, U32>>}
  %Equal.sym(Maybe<&2, R.Th>, List.get(&2, R.Th, old, U32.to_nat(i)), Some{R.Th{pc, caps}}, at) :
    {R.caps.at(_, init) == caps : List<&2, Maybe<&2, U32>>}
  {==}

def prepend(+src: U32, +dst: U32, +pc: U32, +i: U32, +caps: List<&2, Maybe<&2, U32>>, +ops: List<&2, R.Op>,
    +tail: List<&2, R.Th>, +old: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    source: {src == i : U32}, target: {dst == pc : U32}, saved: {R.caps.of(i, old, init) == caps : List<&2, Maybe<&2, U32>>},
    rest: {R.replay(ops, old, init, p) == tail : List<&2, R.Th>}) ->
    {R.replay(R.Op{src, dst, Nil{}} <> ops, old, init, p) == R.Th{pc, caps} <> tail : List<&2, R.Th>}:
  %Equal.sym(U32, src, i, source) : {R.Th{dst, R.caps.of(_, old, init)} <> R.replay(ops, old, init, p) == R.Th{pc, caps} <> tail : List<&2, R.Th>}
  %Equal.sym(U32, dst, pc, target) : {R.Th{_, R.caps.of(i, old, init)} <> R.replay(ops, old, init, p) == R.Th{pc, caps} <> tail : List<&2, R.Th>}
  %Equal.sym(List<&2, Maybe<&2, U32>>, R.caps.of(i, old, init), caps, saved) :
    {R.Th{pc, _} <> R.replay(ops, old, init, p) == R.Th{pc, caps} <> tail : List<&2, R.Th>}
  Equal.cong(List<&2, R.Th>, List<&2, R.Th>, ts => R.Th{pc, caps} <> ts, R.replay(ops, old, init, p), tail, rest)

def count(xs: List<&2, R.Th>) -> Nat:
  List.length(&2, R.Th, xs)

def identity(xs: List<&2, R.Th>, ops: List<&2, R.Op>, +i: U32, +old: List<&2, R.Th>, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    +last: U32, +lastEq: {last == R.seed.id() : U32},
    +suffix: Suffix(old, xs, U32.to_nat(i)), +bound: N.le(Nat.add(U32.to_nat(i), count(xs)), U32.to_nat(last)),
    +same: {R.ops.same(ops, xs, i) == True{} : Bool}) -> {R.replay(ops, old, init, p) == xs : List<&2, R.Th>}:
  match xs ops:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{R.Op{+src, +dst, +saves}, +os}:
      Empty.absurd({R.replay(R.Op{src, dst, saves} <> os, old, init, p) == Nil{} : List<&2, R.Th>}, B.false_ne_true()(same))
    case Con{R.Th{+pc, +caps}, +t} Nil{}:
      Empty.absurd({Nil{} == R.Th{pc, caps} <> t : List<&2, R.Th>}, B.false_ne_true()(same))
    case Con{R.Th{+pc, +caps}, +t} Con{R.Op{+src, +dst, Nil{}}, +next}:
      +h = {R.Th{pc, caps} : R.Th}
      +n = U32.to_nat(i)
      +j = (i + 1 : U32)
      +limit = U32.to_nat(last)
      +left = U32.is_eq(src, i)
      +right = U32.is_eq(dst, pc)
      +both = left && right
      +tr = R.ops.same(next, t, j)
      +head = B.eq_true_of_and_left(both, tr, same)
      +room = span.head(n, count(t), limit, bound)
      +step = Packed.add_one_nat(i, N.lt_of_le_of_lt(1n+n, limit, L.pow2(32n), N.succ_le_of_lt(n, limit, room), L.u32_to_nat_lt(last)))
      no : {U32.is_eq(i, R.seed.id()) == False{} : Bool} = (
        %lastEq : {U32.is_eq(i, _) == False{} : Bool}
        Word.ne.lt(i, last, Word.u32.lt(i, last, room)))
      prepend(src, dst, pc, i, caps, next, t, old, init, p,
        Word.eq.word(src, i, B.eq_true_of_and_left(left, right, head)), Word.eq.word(dst, pc, B.eq_true_of_and_right(left, right, head)),
        capture.at(i, pc, caps, old, init, no, suffix.head(old, h, t, n, suffix)),
        identity(t, next, j, old, init, p, last, lastEq,
          (%Equal.sym(Nat, U32.to_nat(j), 1n+n, step) : Suffix(old, t, _); suffix.next(old, h, t, n, suffix)),
          (%Equal.sym(Nat, U32.to_nat(j), 1n+n, step) : N.le(Nat.add(_, count(t)), limit); span.next(n, count(t), limit, bound)),
          B.eq_true_of_and_right(both, tr, same)))
    case Con{R.Th{+pc, +caps}, +t} Con{R.Op{+src, +dst, Con{+sv, +svs}}, +next}:
      Empty.absurd({R.replay(R.Op{src, dst, sv <> svs} <> next, old, init, p) == R.Th{pc, caps} <> t : List<&2, R.Th>}, B.false_ne_true()(same))

def span.zero(+n: Nat, +last: U32, fit: N.le(n, U32.to_nat(last))) -> N.le(Nat.add(0n, n), U32.to_nat(last)):
  %Equal.sym(Nat, Nat.add(0n, n), n, N.zero_add(n)) : N.le(_, U32.to_nat(last))
  fit

# TrSame can keep its current capture storage: every operation copies its
# own thread unchanged, with neither a fresh seed nor a position write.
def same(+xs: List<&2, R.Th>, +ops: List<&2, R.Op>, +init: List<&2, Maybe<&2, U32>>, +p: U32,
    +last: U32, lastEq: {last == R.seed.id() : U32},
    fit: N.le(count(xs), U32.to_nat(last)), unchanged: {R.ops.same(ops, xs, 0) == True{} : Bool}) ->
    {R.replay(ops, xs, init, p) == xs : List<&2, R.Th>}:
  identity(xs, ops, 0, xs, init, p, last, lastEq, suffix.zero(xs), span.zero(count(xs), last, fit), unchanged)
