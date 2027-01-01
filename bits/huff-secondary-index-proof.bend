import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./field-proof.bend as Word
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-block-proof.bend as Blocks
import ./huff-count-nat-proof.bend as W
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-account-proof.bend as Acct
import ./huff-reserve-owner-proof.bend as O
import ./huff-reserve-ledger-proof.bend as Ledger
import ./huff-root-slots-proof.bend as Slots

def used_le(+used: U32, +count: Nat, +empty: Nat, +capacity: Nat, +width: Nat,
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, total: {Nat.add(count, empty) == capacity : Nat}) ->
    N.le(U32.to_nat(used), Nat.mul(capacity, width)):
  %Equal.sym(Nat, U32.to_nat(used), Nat.mul(count, width), packed) : N.le(_, Nat.mul(capacity, width))
  %total : N.le(Nat.mul(count, width), Nat.mul(_, width))
  N.mul_le_mul_right(count, Nat.add(count, empty), width, N.le_add_right(count, empty))

def offset(+used: U32, +i: U32, +r: Nat, +base: U32, +count: Nat, +width: Nat,
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, exact: {U32.to_nat(base) == Nat.mul(r, width) : Nat}, bound: N.lt(r, count),
    inside: N.lt(U32.to_nat(i), width)) -> N.lt(Nat.add(U32.to_nat(base), U32.to_nat(i)), U32.to_nat(used)):
  %Equal.sym(Nat, U32.to_nat(base), Nat.mul(r, width), exact) : N.lt(Nat.add(_, U32.to_nat(i)), U32.to_nat(used))
  %Equal.sym(Nat, U32.to_nat(used), Nat.mul(count, width), packed) : N.lt(Nat.add(Nat.mul(r, width), U32.to_nat(i)), _)
  Blocks.allocated(r, count, width, U32.to_nat(i), bound, inside)

def mask_for(+base: U32, +n: U32, +cap: Nat, actual: {L.pow2(U32.to_nat(n)) == cap : Nat},
    small: N.lt(U32.to_nat(base), cap), width: N.le(U32.to_nat(n), 32n)) -> {U32.and(base, B.mask(n)) == base : U32}:
  fit : N.lt(U32.to_nat(base), L.pow2(U32.to_nat(n))) =
    (%Equal.sym(Nat, L.pow2(U32.to_nat(n)), cap, actual) : N.lt(U32.to_nat(base), _); small)
  Word.and_mask_small(base, n, width, fit)

def decode_base(+entry: U32, +base: U32, +cap: Nat, actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, ptr: {entry == R.pointer(base) : U32}, small: N.lt(U32.to_nat(base), cap)) ->
    {U32.shrn(entry, 5n) == base : U32}:
  %Equal.sym(U32, entry, R.pointer(base), ptr) : {U32.shrn(_, 5n) == base : U32}
  mask : {U32.and(base, B.mask(27)) == base : U32} = mask_for(base, 27, cap, actual, small, {==})
  F.decode(base, mask)

def base_bound(+b: Nat, +i: Nat, +used: Nat, inside: N.lt(Nat.add(b, i), used)) -> N.lt(b, used):
  N.lt_of_le_of_lt(b, Nat.add(b, i), used, N.le_add_right(b, i), inside)

def index_bounds(+entry: U32, +used: U32, +i: U32, +base: U32, +depth: Nat, +limit: Nat, +cap: Nat,
    actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, ht: N.le(U32.to_nat(used), cap), hw: N.lt(U32.to_nat(used), limit), modulus: {L.pow2(32n) == limit : Nat},
    capacity: N.le(U32.to_nat(used), L.pow2(depth)), ptr: {entry == R.pointer(base) : U32}, +inside: N.lt(Nat.add(U32.to_nat(base), U32.to_nat(i)), U32.to_nat(used))) ->
    N.lt(U32.to_nat(U32.add(U32.shrn(entry, 5n), i)), L.pow2(depth)):
  +sum = Nat.add(U32.to_nat(base), U32.to_nat(i))
  +b = U32.to_nat(base)
  +end = U32.to_nat(used)
  bfit : N.lt(b, cap) = N.lt_of_lt_of_le(b, end, cap, base_bound(b, U32.to_nat(i), end, inside), ht)
  +base_eq = decode_base(entry, base, cap, actual, ptr, bfit)
  +add = W.add(base, i, limit, modulus, N.lt_trans(sum, end, limit, inside, hw))
  %Equal.sym(U32, U32.shrn(entry, 5n), base, base_eq) : N.lt(U32.to_nat(U32.add(_, i)), L.pow2(depth))
  %Equal.sym(Nat, U32.to_nat(U32.add(base, i)), sum, add) : N.lt(_, L.pow2(depth))
  N.lt_of_lt_of_le(sum, end, L.pow2(depth), inside, capacity)

def owned(+entry: U32, +used: U32, +suffix: U32, +depth: Nat, +limit: Nat, +cap: Nat, +count: Nat, +width: Nat,
    actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, ht: N.le(U32.to_nat(used), cap), hw: N.lt(U32.to_nat(used), limit),
    modulus: {L.pow2(32n) == limit : Nat}, fits_depth: N.le(U32.to_nat(used), L.pow2(depth)),
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, suffix_fit: N.lt(U32.to_nat(suffix), width), alloc: O.Allocation<entry, count, width>) ->
    N.lt(U32.to_nat(U32.add(U32.shrn(entry, 5n), suffix)), L.pow2(depth)):
  O.Allocated{+rank, +base, ptr, exact, live} = alloc
  inside : N.lt(Nat.add(U32.to_nat(base), U32.to_nat(suffix)), U32.to_nat(used)) = offset(used, suffix, rank, base, count, width, packed, exact, live, suffix_fit)
  index_bounds(entry, used, suffix, base, depth, limit, cap, actual, ht, hw, modulus, fits_depth, ptr, inside)

def at(+r: R.Layout, +width: U32, +d: Nat, +j: U32, +suffix: U32, +depth: Nat, +limit: Nat, +cap: Nat,
    modulus: {L.pow2(32n) == limit : Nat}, +fits_word: N.lt(Nat.mul(L.pow2(d), U32.to_nat(width)), limit),
    actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, fits_pointer: N.le(Nat.mul(L.pow2(d), U32.to_nat(width)), cap),
    fits_depth: N.le(U32.to_nat(Acct.used(r)), L.pow2(depth)), ledger: Ledger.Ledger<r, width, d, j>,
    nonempty: {U32.is_eq(A.get(F.tree(r), j), 0) == False{} : Bool}, suffix_fit: N.lt(U32.to_nat(suffix), U32.to_nat(width))) ->
    N.lt(U32.to_nat(U32.add(U32.shrn(A.get(F.tree(r), j), 5n), suffix)), L.pow2(depth)):
  Ledger.Has{+count, +packed, total, shape, owner} = ledger
  +used = Acct.used(r)
  +w = U32.to_nat(width)
  +size = Nat.mul(L.pow2(d), w)
  +entry = A.get(F.tree(r), j)
  +below = used_le(used, count, Slots.free(F.tree(r)), L.pow2(d), w, packed, total)
  ht : N.le(U32.to_nat(used), cap) = N.le_trans(U32.to_nat(used), size, cap, below, fits_pointer)
  hw : N.lt(U32.to_nat(used), limit) = N.lt_of_le_of_lt(U32.to_nat(used), size, limit, below, fits_word)
  owned(entry, used, suffix, depth, limit, cap, count, w, actual, ht, hw, modulus, fits_depth, packed, suffix_fit,
    O.occupied(entry, count, w, owner, nonempty))
