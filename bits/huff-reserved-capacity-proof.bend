import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-depth-proof.bend as Depth
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-reserve-coverage-proof.bend as Coverage
import ./huff-reserve-ledger-proof.bend as Ledger
import ./huff-reserve-plan-proof.bend as Plan
import ./huff-root-slots-proof.bend as Slots
import ./huff-secondary-index-proof.bend as Index

def duplicate(+d: Nat, +i: U32, +h: N.lt(U32.to_nat(i), L.pow2(d))) -> N.lt(U32.to_nat(i), L.pow2(d)) & N.lt(U32.to_nat(i), L.pow2(d)):
  (h, h)

def root_copy(long: Bool, +d: Nat, +i: U32, h: Lookup.root_bound(long, d, i)) -> Lookup.root_bound(long, d, i) & Lookup.root_bound(long, d, i):
  match long:
    case False{}: (Unit{}, Unit{})
    case True{}: duplicate(d, i, h)

def duplicate_cons(+l: Bool, +d: Nat, +i: U32, T: Type, h: Lookup.root_bound(l, d, i) & Lookup.root_bound(l, d, i), rest: T & T) ->
    (Lookup.root_bound(l, d, i) & T) & (Lookup.root_bound(l, d, i) & T):
  (a, b) = h
  (c, e) = rest
  ((a, c), (b, e))

def bounds_pair(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +d: Nat, bounds: Lookup.bounded(es, msb, root, d)) ->
    Lookup.bounded(es, msb, root, d) & Lookup.bounded(es, msb, root, d):
  match es:
    case Nil{}: (Unit{}, Unit{})
    case Con{B.Encoding{s, +l, c}, +tail}:
      (h, rest) = bounds
      +long = U32.is_gt(l, root)
      +i = B.prefix(msb, root, l, c)
      duplicate_cons(long, d, i, Lookup.bounded(tail, msb, root, d), root_copy(long, d, i, h), bounds_pair(tail, msb, root, d, rest))

def used_bound(+r: R.Layout, +w: U32, +d: Nat, +j: U32, +upper: Nat, h: N.le(Nat.mul(L.pow2(d), U32.to_nat(w)), upper),
    ledger: Ledger.Ledger<r, w, d, j>) -> N.le(U32.to_nat(Account.used(r)), upper) & Ledger.Ledger<r, w, d, j>:
  Ledger.Has{+count, +packed, +all, sh, owner} = ledger
  +a = Account.used(r)
  +size = Nat.mul(L.pow2(d), U32.to_nat(w))
  (N.le_trans(U32.to_nat(a), size, upper, Index.used_le(a, count, Slots.free(F.tree(r)), L.pow2(d), U32.to_nat(w), packed, all), h),
    Ledger.Has{count, packed, all, sh, owner})

def enough(+v: U32, +depth: Nat, +fuel: Nat, facts: Depth.Bounds(v, depth, fuel)) -> N.le(U32.to_nat(v), L.pow2(depth)):
  (fits, bound) = facts
  fits

def finish(+r: R.Layout, +w: U32, +d: Nat, +j: U32, +suffix: U32, +fuel: Nat, +limit: Nat, +pointer_cap: Nat,
    +word_eq: {L.pow2(32n) == limit : Nat}, horizon: N.lt(1n+L.pow2(fuel), limit),
    fits_word: N.lt(Nat.mul(L.pow2(d), U32.to_nat(w)), limit), pointer_eq: {L.pow2(U32.to_nat(27)) == pointer_cap : Nat},
    fits_ptr: N.le(Nat.mul(L.pow2(d), U32.to_nat(w)), pointer_cap),
    ledger: N.le(U32.to_nat(Account.used(r)), L.pow2(fuel)) & Ledger.Ledger<r, w, d, j>,
    nz: Coverage.Occupied(r, j), inside: N.lt(U32.to_nat(suffix), U32.to_nat(w))) ->
    N.lt(U32.to_nat(U32.add(U32.shrn(A.get(F.tree(r), j), 5n), suffix)), L.pow2(B.depth(fuel, Account.used(r), 0n))):
  (used_fit, state) = ledger
  +a = Account.used(r)
  +depth = B.depth(fuel, a, 0n)
  Index.at(r, w, d, j, suffix, depth, limit, pointer_cap, word_eq, fits_word, pointer_eq, fits_ptr,
    enough(a, depth, fuel, Depth.cover(fuel, a, limit, word_eq, horizon, used_fit)), state, nz, inside)

def safe(+es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +d: Nat, +j: U32, +suffix: U32,
    +fuel: Nat, +limit: Nat, +pointer_cap: Nat, +word_eq: {L.pow2(32n) == limit : Nat}, horizon: N.lt(1n+L.pow2(fuel), limit),
    +fits_word: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), limit), pointer_eq: {L.pow2(U32.to_nat(27)) == pointer_cap : Nat},
    fits_ptr: N.le(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), pointer_cap),
    fits_fuel: N.le(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), L.pow2(fuel)),
    +hd: N.lt(d, 32n), +hj: N.lt(U32.to_nat(j), L.pow2(d)), inside: N.lt(U32.to_nat(suffix), U32.to_nat(R.size(root, max))),
    bounds: Lookup.bounded(es, msb, root, d) & Lookup.bounded(es, msb, root, d), visit: Coverage.visits(es, msb, root, j)) ->
    N.lt(U32.to_nat(U32.add(U32.shrn(A.get(F.tree(Plan.run(es, msb, root, max, R.Reserved{A.zeros(d), 0})), j), 5n), suffix)),
      L.pow2(B.depth(fuel, Account.used(Plan.run(es, msb, root, max, R.Reserved{A.zeros(d), 0})), 0n))):
  (b1, b2) = bounds
  +w = R.size(root, max)
  +initial : R.Layout = R.Reserved{A.zeros(d), 0}
  +r = Plan.run(es, msb, root, max, initial)
  state : Ledger.Ledger<r, w, d, j> = Ledger.run(es, msb, root, max, initial, d, j, limit, word_eq, fits_word, hd, hj, b1, Ledger.start(w, d, j))
  nz : Coverage.Occupied(r, j) = Coverage.cover(es, msb, root, max, initial, d, j, A.zeros_shape(d), hd, hj, b2, Fail{visit})
  finish(r, w, d, j, suffix, fuel, limit, pointer_cap, word_eq, horizon, fits_word, pointer_eq, fits_ptr,
    used_bound(r, w, d, j, L.pow2(fuel), fits_fuel, state), nz, inside)