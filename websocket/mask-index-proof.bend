import Base
import ./mask-word-proof.bend as Mask
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Bound
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def shape(n: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32, sh: Bound.shape(d, Packed.as_bits(t))) ->
    Bound.shape(d, Packed.as_bits(Mask.mask_tree(n, t, i, key))):
  match n:
    case 0n:
      sh
    case 1n+p:
      shape(p, d, Mask.store(t, i, key), U32.add(i, 1), key, Packed.set_shape(d, t, i, U32.xor(Tree.read(U32, t, i), key), sh))

def limit.next(+p: Nat, +i: U32, +lim: Nat, h: MNat.lt(1n+Nat.add(p, U32.to_nat(i)), lim), e: {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}) ->
    MNat.lt(Nat.add(p, U32.to_nat(U32.add(i, 1))), lim):
  +at = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(U32.add(i, 1)), 1n+at, e) : MNat.lt(Nat.add(p, _), lim)
  %Equal.sym(Nat, Nat.add(p, 1n+at), 1n+Nat.add(p, at), MNat.add_succ(p, at)) : MNat.lt(_, lim)
  h

def step(+p: Nat, +i: U32, +lim: Nat, h: MNat.lt(1n+Nat.add(p, U32.to_nat(i)), lim)) -> MNat.lt(1n+U32.to_nat(i), lim):
  +at = U32.to_nat(i)
  MNat.lt_of_le_of_lt(1n+at, 1n+Nat.add(p, at), lim, MNat.succ_le_succ(at, Nat.add(p, at), Packed.le_add_left(at, p)), h)

def different(+i: U32, +j: U32, before: MNat.lt(U32.to_nat(i), U32.to_nat(j))) -> {U32.is_eq(i, j) == False{} : Bool}:
  +a = U32.to_nat(i)
  +b = U32.to_nat(j)
  %Equal.sym(Bool, U32.is_eq(i, j), Nat.is_eq(a, b), Lemmas.u32_is_eq_nat(i, j)) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), MNat.is_eq_comm(a, b)) : {_ == False{} : Bool}
  Packed.nat_eq_false_gt(a, b, before)

def first(+p: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32, +lim: Nat,
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +cap: MNat.le(lim, 1n+Lemmas.pow2(d)), +depth: MNat.lt(d, 32n),
    sh: Bound.shape(d, Packed.as_bits(t)), +room: MNat.lt(1n+Nat.add(p, U32.to_nat(i)), lim)) ->
    {Tree.read(U32, Mask.mask_tree(1n+p, t, i, key), i) == U32.xor(Tree.read(U32, t, i), key) : U32}:
  +at = U32.to_nat(i)
  +next = U32.add(i, 1)
  +s = step(p, i, lim, room)
  +e = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+at, lim, Lemmas.pow2(32n), s, wide))
  +after : MNat.lt(at, U32.to_nat(next)) = (%Equal.sym(Nat, U32.to_nat(next), 1n+at, e) : MNat.lt(at, _); MNat.lt_succ_self(at))
  Mask.mask_hit(p, t, i, key, Packed.outside_numeric(p, d, t, next, i, lim, sh, depth, cap, wide, after, limit.next(p, i, lim, room, e)))

def point(k: Nat, n: Nat, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +key: U32, +lim: Nat,
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +cap: MNat.le(lim, 1n+Lemmas.pow2(d)), +depth: MNat.lt(d, 32n),
    sh: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +inside: MNat.lt(k, n), +room: MNat.lt(Nat.add(n, U32.to_nat(i)), lim)) ->
    {Tree.read(U32, Mask.mask_tree(n, t, i, key), Packed.advance(k, i)) == U32.xor(Tree.read(U32, t, Packed.advance(k, i)), key) : U32}:
  match k n sh:
    case 0n 0n _:
      Empty.absurd({Tree.read(U32, t, i) == U32.xor(Tree.read(U32, t, i), key) : U32}, MBool.false_ne_true()(inside))
    case 0n 1n+ +p Tuple{ha, hb}:
      first(p, d, t, i, key, lim, wide, cap, depth, ha, room)
    case 1n+k 0n _:
      Empty.absurd({Tree.read(U32, t, Packed.advance(1n+k, i)) == U32.xor(Tree.read(U32, t, Packed.advance(1n+k, i)), key) : U32}, MBool.false_ne_true()(inside))
    case 1n+ +k 1n+ +p Tuple{before_shape, after_shape}:
      +at = U32.to_nat(i)
      +next = U32.add(i, 1)
      +t1 = Mask.store(t, i, key)
      +j = Packed.advance(1n+k, i)
      +jn : Nat = 1n+Nat.add(k, at)
      +fin : Nat = 1n+Nat.add(p, at)
      +strict : MNat.lt(jn, fin) = MNat.add_lt_add_right(1n+k, 1n+p, at, inside)
      +r : MNat.lt(jn, lim) = MNat.lt_trans(jn, fin, lim, strict, room)
      +ej = Packed.advance_nat(1n+k, i, lim, wide, r)
      +jl : MNat.lt(U32.to_nat(j), fin) = (%Equal.sym(Nat, U32.to_nat(j), jn, ej) : MNat.lt(_, fin); strict)
      +before : MNat.lt(at, U32.to_nat(j)) = (
        %Equal.sym(Nat, U32.to_nat(j), jn, ej) : MNat.lt(at, _)
        MNat.lt_of_le_of_lt(at, Nat.add(k, at), jn, Packed.le_add_left(at, k), MNat.lt_succ_self(Nat.add(k, at))))
      +fb = MNat.le_of_lt_succ(fin, Lemmas.pow2(d), MNat.lt_of_lt_of_le(fin, lim, 1n+Lemmas.pow2(d), room, cap))
      +jd = MNat.lt_of_lt_of_le(U32.to_nat(j), fin, Lemmas.pow2(d), jl, fb)
      +ib = MNat.lt_trans(at, U32.to_nat(j), Lemmas.pow2(d), before, jd)
      +v = U32.xor(Tree.read(U32, t, i), key)
      +e = Packed.add_one_nat(i, MNat.lt_of_lt_of_le(1n+at, lim, Lemmas.pow2(32n), step(p, i, lim, room), wide))
      +apart = Packed.apart_bounded(d, t, i, j, before_shape, depth, ib, jd, different(i, j, before))
      %Packed.read_set_other(t, i, j, v, apart) : {Tree.read(U32, Mask.mask_tree(p, t1, next, key), j) == U32.xor(_, key) : U32}
      point(k, p, d, t1, next, key, lim, wide, cap, depth, Bound.shape_copy(d, Packed.as_bits(t1), Packed.set_shape(d, t, i, v, after_shape)), inside, limit.next(p, i, lim, room, e))

def from_zero(+j: U32, +n: Nat, +d: Nat, +t: Tree.Tree<U32>, +key: U32, +lim: Nat,
    +wide: MNat.le(lim, Lemmas.pow2(32n)), +cap: MNat.le(lim, 1n+Lemmas.pow2(d)), +depth: MNat.lt(d, 32n),
    sh: Bound.shape(d, Packed.as_bits(t)), +inside: MNat.lt(U32.to_nat(j), n), +room: MNat.lt(n, lim)) ->
    {Tree.read(U32, Mask.mask_tree(n, t, 0, key), j) == U32.xor(Tree.read(U32, t, j), key) : U32}:
  +i = U32.to_nat(j)
  +limit_i = MNat.lt_trans(i, n, lim, inside, room)
  +a : MNat.lt(Nat.add(i, 0n), lim) = (%MNat.add_zero_sym(i) : MNat.lt(_, lim); limit_i)
  +e = Equal.trans(Nat, U32.to_nat(Packed.advance(i, 0)), Nat.add(i, 0n), i, Packed.advance_nat(i, 0, lim, wide, a), MNat.add_zero(i))
  +ej = Lemmas.u32_to_nat_inj(Packed.advance(i, 0), j, e)
  +nr : MNat.lt(Nat.add(n, 0n), lim) = (%MNat.add_zero_sym(n) : MNat.lt(_, lim); room)
  %ej : {Tree.read(U32, Mask.mask_tree(n, t, 0, key), _) == U32.xor(Tree.read(U32, t, _), key) : U32}
  point(i, n, d, t, 0, key, lim, wide, cap, depth, Bound.shape_copy(d, Packed.as_bits(t), sh), inside, nr)
