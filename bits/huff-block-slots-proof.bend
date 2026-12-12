import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./huff-reserve-proof.bend as R
import ./huff-reserve-account-proof.bend as Count
import ./huff-reserve-frame-proof.bend as RF
import ./huff-reserve-owner-proof.bend as Owner
import ./huff-reserve-ledger-proof.bend as Ledger
import ./huff-reserve-coverage-proof.bend as Cover
import ./huff-root-slots-proof.bend as Slots
import ./huff-secondary-index-proof.bend as Index
import ./huff-secondary-slot-proof.bend as Physical
import ./huff-table-limits-proof.bend as Limit
import ./huff-depth-proof.bend as Depth
import ./field-proof.bend as Field

def end_bound(+rank: Nat, +count: Nat, +width: Nat, h: N.lt(rank, count)) -> N.le(Nat.add(Nat.mul(rank, width), width), Nat.mul(count, width)):
  %N.add_comm(width, Nat.mul(rank, width)) : N.le(_, Nat.mul(count, width))
  N.mul_le_mul_right(1n+rank, count, width, N.succ_le_of_lt(rank, count, h))

def twice(+base: Nat, +width: Nat, +used: Nat, +size: Nat, end: N.le(Nat.add(base, width), used), used_fit: N.le(used, size),
    small: N.le(width, size)) -> N.le(Nat.add(Nat.add(base, width), width), Nat.double(size)):
  %Equal.sym(Nat, Nat.double(size), Nat.add(size, size), N.double_eq_add(size)) : N.le(Nat.add(Nat.add(base, width), width), _)
  N.add_le_add(Nat.add(base, width), width, size, size, N.le_trans(Nat.add(base, width), used, size, end, used_fit), small)

type Live<-e: U32, -used: U32, -width: Nat, -depth: Nat, -limit: Nat> is Data:
  Live{rank: Nat, base: U32, ptr: {e == R.pointer(base) : U32}, rank_at: {U32.to_nat(base) == Nat.mul(rank, width) : Nat},
    base_at: {U32.to_nat(Physical.base(e)) == Nat.mul(rank, width) : Nat},
    depth_fit: N.lt(depth, 32n), block: Physical.Block<e, width, depth, limit>}

def shape_live(+e: U32, +used: U32, +width: Nat, +depth: Nat, +limit: Nat, +pointer_cap: Nat, +size: Nat, +count: Nat,
    pointer_eq: {L.pow2(U32.to_nat(27)) == pointer_cap : Nat}, used_ptr: N.le(U32.to_nat(used), pointer_cap),
    +used_fit: N.le(U32.to_nat(used), size), width_fit: N.le(width, size), positive: N.lt(0n, width), twice_fit: N.lt(Nat.double(size), limit),
    +depth_fit: N.le(U32.to_nat(used), L.pow2(depth)), depth_lt: N.lt(depth, 32n),
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, witness: Owner.Allocation<e, count, width>) ->
    Live<e, used, width, depth, limit>:
  Owner.Allocated{+rank, +base, +ptr, +at, has} = witness
  +b = U32.to_nat(base)
  +u = U32.to_nat(used)
  +bound = Nat.add(b, width)
  +rest = Nat.mul(rank, width)
  +end : N.le(bound, u) = (
    %Equal.sym(Nat, b, rest, at) : N.le(Nat.add(_, width), u)
    %Equal.sym(Nat, u, Nat.mul(count, width), packed) : N.le(Nat.add(rest, width), _)
    end_bound(rank, count, width, has))
  +pos : N.lt(b, bound) = (%N.add_zero(b) : N.lt(_, bound); N.add_lt_add_left(0n, width, b, positive))
  +first = N.lt_of_lt_of_le(b, bound, pointer_cap, pos, N.le_trans(bound, u, pointer_cap, end, used_ptr))
  +decoded = Index.decode_base(e, base, pointer_cap, pointer_eq, ptr, first)
  +phys = U32.to_nat(Physical.base(e))
  +base_eq = Equal.trans(Nat, phys, b, rest, Equal.cong(U32, Nat, U32.to_nat, Physical.base(e), base, decoded), at)
  +ceil = Nat.add(Nat.add(b, width), width)
  +room : N.lt(ceil, limit) = N.lt_of_le_of_lt(ceil, Nat.double(size), limit, twice(b, width, u, size, end, used_fit, width_fit), twice_fit)
  Live{rank, base, ptr, at, base_eq, depth_lt, Physical.InTable{
    (%Equal.sym(U32, Physical.base(e), base, decoded) : N.le(Nat.add(U32.to_nat(_), width), L.pow2(depth)); N.le_trans(bound, u, L.pow2(depth), end, depth_fit)),
    (%Equal.sym(U32, Physical.base(e), base, decoded) : N.lt(Nat.add(Nat.add(U32.to_nat(_), width), width), limit); room)}}

def block_width(+d: Nat, +w: Nat) -> N.le(w, Nat.mul(L.pow2(d), w)):
  %N.one_mul(w) : N.le(_, Nat.mul(L.pow2(d), w))
  N.mul_le_mul_right(1n, L.pow2(d), w, N.succ_le_of_lt(0n, L.pow2(d), Field.pow2_pos(d)))

def live_depth(+e: U32, +used: U32, +width: Nat, +limit: Nat, +cap: Nat, +size: Nat, +count: Nat,
    pointer_eq: {L.pow2(U32.to_nat(27)) == cap : Nat}, used_ptr: N.le(U32.to_nat(used), cap),
    used_fit: N.le(U32.to_nat(used), size), width_fit: N.le(width, size), positive: N.lt(0n, width), twice_fit: N.lt(Nat.double(size), limit),
    depth: Depth.Bounds(used, B.depth(16n, used, 0n), 16n),
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, witness: Owner.Allocation<e, count, width>) ->
    Live<e, used, width, B.depth(16n, used, 0n), limit>:
  (fit, in_fuel) = depth
  +d = B.depth(16n, used, 0n)
  shape_live(e, used, width, d, limit, cap, size, count, pointer_eq, used_ptr, used_fit, width_fit, positive, twice_fit, fit, Limit.fit(d, in_fuel), packed, witness)

def occupied(+r: R.Layout, +w: U32, +d: Nat, +key: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    word: {L.pow2(32n) == limit : Nat}, ptr: {L.pow2(U32.to_nat(27)) == cap : Nat},
    +fuel_eq: {L.pow2(16n) == fuel_cap : Nat}, pointer_fit: N.le(Nat.mul(L.pow2(d), U32.to_nat(w)), cap),
    slots_fit: N.le(Nat.mul(L.pow2(d), U32.to_nat(w)), fuel_cap),
    twice_fit: N.lt(Nat.double(Nat.mul(L.pow2(d), U32.to_nat(w))), limit), horizon: N.lt(1n+fuel_cap, limit),
    positive: N.lt(0n, U32.to_nat(w)), nz: Cover.Occupied(r, key), ledger: Ledger.Ledger<r, w, d, key>) ->
    Live<A.get(RF.tree(r), key), Count.used(r), U32.to_nat(w), B.depth(16n, Count.used(r), 0n), limit>:
  Ledger.Has{+count, +packed, total, sh, owner} = ledger
  +e = A.get(RF.tree(r), key)
  +used = Count.used(r)
  +size = Nat.mul(L.pow2(d), U32.to_nat(w))
  +h = Index.used_le(used, count, Slots.free(RF.tree(r)), L.pow2(d), U32.to_nat(w), packed, total)
  +cap_fit = N.le_trans(U32.to_nat(used), size, cap, h, pointer_fit)
  +fuel_fit : N.le(U32.to_nat(used), L.pow2(16n)) = (
    %Equal.sym(Nat, L.pow2(16n), fuel_cap, fuel_eq) : N.le(U32.to_nat(used), _)
    N.le_trans(U32.to_nat(used), size, fuel_cap, h, slots_fit))
  +safe : N.lt(1n+L.pow2(16n), limit) = (%Equal.sym(Nat, L.pow2(16n), fuel_cap, fuel_eq) : N.lt(1n+_, limit); horizon)
  live_depth(e, used, U32.to_nat(w), limit, cap, size, count, ptr, cap_fit, h, block_width(d, U32.to_nat(w)), positive, twice_fit,
    Depth.cover(16n, used, limit, word, safe, fuel_fit), packed, Owner.occupied(e, count, U32.to_nat(w), owner, nz))
