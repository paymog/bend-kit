import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./capacity-proof.bend as Cap
import ./field-proof.bend as F
import ./huff-block-slots-proof.bend as Block
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-coverage-proof.bend as Cover
import ./huff-reserve-disjoint-proof.bend as Distinct
import ./huff-reserve-frame-proof.bend as RF
import ./huff-reserve-fresh-proof.bend as Fresh
import ./huff-reserve-ledger-proof.bend as Ledger
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-reserve-plan-proof.bend as Plan
import ./huff-reserve-proof.bend as R
import ./huff-table-limits-proof.bend as Limits

def size(+root: U32, +max: U32) -> Nat:
  Nat.mul(L.pow2(U32.to_nat(root)), U32.to_nat(R.size(root, max)))

type Geometry<-root: U32, -max: U32, -limit: Nat, -pointer_cap: Nat, -fuel_cap: Nat> is Data:
  Budgets{word: {L.pow2(32n) == limit : Nat}, ptr: {L.pow2(U32.to_nat(27)) == pointer_cap : Nat}, fuel: {L.pow2(16n) == fuel_cap : Nat},
    hd: N.lt(U32.to_nat(root), 32n), hm: N.lt(U32.to_nat(max), 32n), root_le: N.le(U32.to_nat(root), U32.to_nat(max)),
    width: {U32.to_nat(R.size(root, max)) == L.pow2(U32.to_nat(U32.sub(max, root))) : Nat},
    positive: N.lt(0n, U32.to_nat(R.size(root, max))), exact: {size(root, max) == L.pow2(U32.to_nat(max)) : Nat},
    slots: N.le(size(root, max), fuel_cap), address: N.lt(size(root, max), limit), pointer: N.lt(size(root, max), pointer_cap),
    twice: N.lt(Nat.double(size(root, max)), limit), horizon: N.lt(1n+fuel_cap, limit)}

def geometry(+root: U32, +max: U32, +limit: Nat, +pointer_cap: Nat, +fuel_cap: Nat, +word: {L.pow2(32n) == limit : Nat}, +ptr: {L.pow2(U32.to_nat(27)) == pointer_cap : Nat},
    +fuel: {L.pow2(16n) == fuel_cap : Nat}, +le: N.le(U32.to_nat(root), U32.to_nat(max)), +max16: N.le(U32.to_nat(max), 16n)) ->
    Geometry<root, max, limit, pointer_cap, fuel_cap>:
  +r = U32.to_nat(root)
  +m = U32.to_nat(max)
  +h = Limits.fit(m, max16)
  +root_fit = N.lt_of_le_of_lt(r, m, 32n, le, h)
  +width = Limits.width(root, max, le, h)
  +slots = size(root, max)
  +eq = Limits.capacity(root, max, le, width)
  +lim = L.pow2(m)
  +size16 : N.le(slots, fuel_cap) = (%Equal.sym(Nat, slots, lim, eq) : N.le(_, fuel_cap); %fuel : N.le(lim, _); Cap.pow_le(m, 16n, max16))
  +addr : N.lt(slots, limit) = (%Equal.sym(Nat, slots, lim, eq) : N.lt(_, limit); %word : N.lt(lim, _); F.pow2_lt(m, 32n, h))
  +pfit : N.lt(slots, pointer_cap) = (%Equal.sym(Nat, slots, lim, eq) : N.lt(_, pointer_cap); %ptr : N.lt(lim, _);
    F.pow2_lt(m, U32.to_nat(27), N.lt_of_le_of_lt(m, 16n, U32.to_nat(27), max16, {==})))
  +twice : N.lt(Nat.double(slots), limit) = (%Equal.sym(Nat, slots, lim, eq) : N.lt(Nat.double(_), limit); Limits.double_fit(m, limit, word, max16))
  +pos : N.lt(0n, U32.to_nat(R.size(root, max))) = (
    %Equal.sym(Nat, U32.to_nat(R.size(root, max)), L.pow2(U32.to_nat(U32.sub(max, root))), width) : N.lt(0n, _)
    F.pow2_pos(U32.to_nat(U32.sub(max, root))))
  +horizon : N.lt(1n+fuel_cap, limit) = (%fuel : N.lt(1n+_, limit); Limits.step_room(16n, limit, Limits.double_fit(16n, limit, word, {==})))
  Budgets{word, ptr, fuel, root_fit, h, le, width, pos, eq, size16, addr, pfit, twice, horizon}

def initial(+root: U32) -> R.Layout:
  R.Reserved{A.zeros(U32.to_nat(root)), 0}

def booked(+es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32) -> R.Layout:
  Plan.run(es, msb, root, max, initial(root))

def depth(+r: R.Layout) -> Nat:
  B.depth(16n, Account.used(r), 0n)

def live(+es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +key: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    dims: Geometry<root, max, limit, cap, fuel_cap>, +key_fit: N.lt(U32.to_nat(key), L.pow2(U32.to_nat(root))),
    plan: Lookup.bounded(es, msb, root, U32.to_nat(root)) & Lookup.bounded(es, msb, root, U32.to_nat(root)), witness: Cover.visits(es, msb, root, key)) ->
    Block.Live<A.get(RF.tree(booked(es, msb, root, max)), key), Account.used(booked(es, msb, root, max)), U32.to_nat(R.size(root, max)), depth(booked(es, msb, root, max)), limit>:
  Budgets{+word, ptr, fuel, +hd, hm, root_le, width, pos, exact, slots, addr, pointer, twice, horizon} = dims
  (ps, cs) = plan
  +d = U32.to_nat(root)
  +w = R.size(root, max)
  +i = initial(root)
  +r = booked(es, msb, root, max)
  +space = size(root, max)
  ledger : Ledger.Ledger<r, w, d, key> = Ledger.run(es, msb, root, max, i, d, key, limit, word, addr, hd, key_fit, ps, Ledger.start(w, d, key))
  nz : Cover.Occupied(r, key) = Cover.cover(es, msb, root, max, i, d, key, A.zeros_shape(d), hd, key_fit, cs, Fail{witness})
  +pointer_le : N.le(Nat.mul(L.pow2(d), U32.to_nat(w)), cap) = N.le_of_lt(space, cap, pointer)
  result : Block.Live<A.get(RF.tree(r), key), Account.used(r), U32.to_nat(w), B.depth(16n, Account.used(r), 0n), limit> =
    Block.occupied(r, w, d, key, limit, cap, fuel_cap, word, ptr, fuel, pointer_le, slots, twice, horizon, pos, nz, ledger)
  result

def apart_out(+r: R.Layout, +w: U32, +d: Nat, +x: U32, +y: U32, info: Distinct.Separate<r, w, d, x, y>) ->
    Fresh.Apart(A.get(RF.tree(r), x), A.get(RF.tree(r), y)):
  Distinct.Both{left, right, apart} = info
  apart

def apart(+es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +x: U32, +y: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    dims: Geometry<root, max, limit, cap, fuel_cap>, hx: N.lt(U32.to_nat(x), L.pow2(U32.to_nat(root))), hy: N.lt(U32.to_nat(y), L.pow2(U32.to_nat(root))),
    ne: {U32.is_eq(x, y) == False{} : Bool}, plan: Lookup.bounded(es, msb, root, U32.to_nat(root))) ->
    Fresh.Apart(A.get(RF.tree(booked(es, msb, root, max)), x), A.get(RF.tree(booked(es, msb, root, max)), y)):
  Budgets{word, ptr, fuel, hd, hm, root_le, width, pos, exact, slots, addr, pointer, twice, horizon} = dims
  +d = U32.to_nat(root)
  +w = R.size(root, max)
  apart_out(booked(es, msb, root, max), w, d, x, y,
    Distinct.run(es, msb, root, max, initial(root), d, x, y, limit, cap, word, ptr, addr, pointer, pos, hd, hx, hy, ne, plan, A.zeros_shape(d), Distinct.start(w, d, x, y)))

def shape_out(+r: R.Layout, +w: U32, +d: Nat, +key: U32, ledger: Ledger.Ledger<r, w, d, key>) -> A.shape(d, RF.tree(r)):
  Ledger.Has{count, packed, total, shape, owner} = ledger
  shape

def shape(+es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +limit: Nat, +cap: Nat, +fuel_cap: Nat,
    dims: Geometry<root, max, limit, cap, fuel_cap>, plan: Lookup.bounded(es, msb, root, U32.to_nat(root))) ->
    A.shape(U32.to_nat(root), RF.tree(booked(es, msb, root, max))):
  Budgets{word, ptr, fuel, hd, hm, root_le, width, pos, exact, slots, addr, pointer, twice, horizon} = dims
  +d = U32.to_nat(root)
  +w = R.size(root, max)
  shape_out(booked(es, msb, root, max), w, d, 0,
    Ledger.run(es, msb, root, max, initial(root), d, 0, limit, word, addr, hd, F.pow2_pos(d), plan, Ledger.start(w, d, 0)))
