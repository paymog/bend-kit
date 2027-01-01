import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-account-proof.bend as Account
import ./huff-reserve-owner-proof.bend as O
import ./huff-reserve-lookup-proof.bend as Lookup
import ./huff-reserve-plan-proof.bend as Plan
import ./huff-root-slots-proof.bend as Slots

type Ledger<-r: R.Layout, -width: U32, -d: Nat, -j: U32> is Type:
  Has{count: Nat,
    packed: {U32.to_nat(Account.used(r)) == Nat.mul(count, U32.to_nat(width)) : Nat},
    total: {Nat.add(count, Slots.free(F.tree(r))) == L.pow2(d) : Nat},
    shape: A.shape(d, F.tree(r)),
    owner: O.Owner<A.get(F.tree(r), j), count, U32.to_nat(width)>}

def start(+width: U32, +d: Nat, +j: U32) -> Ledger<R.Reserved{A.zeros(d), 0}, width, d, j>:
  Has{0n, {==}, Slots.full(d), A.zeros_shape(d), O.Free{A.zeros_get(d, j)}}

def grow(+i: U32, +j: U32, +used: U32, +width: U32, +d: Nat, +t: A.Tree, +limit: Nat,
    modulus: {L.pow2(32n) == limit : Nat}, cap: N.lt(Nat.mul(L.pow2(d), U32.to_nat(width)), limit),
    +empty: {U32.is_eq(A.get(t, i), 0) == True{} : Bool}, hd: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), +count: Nat,
    +packed: {U32.to_nat(used) == Nat.mul(count, U32.to_nat(width)) : Nat}, total: {Nat.add(count, Slots.free(t)) == L.pow2(d) : Nat},
    shapes: A.shape(d, t) & A.shape(d, t), owner: O.Owner<A.get(t, j), count, U32.to_nat(width)>) ->
    Ledger<R.claim(True{}, i, width, used, t), width, d, j>:
  (for_set, for_owner) = shapes
  +ptr = R.pointer(used)
  +next = A.set(t, i, ptr)
  +cap_n = L.pow2(d)
  +w = U32.to_nat(width)
  +spent = Slots.consume(t, i, ptr, empty, Slots.flag(U32.is_eq(ptr, 0), used, {==}))
  +total2 = Account.spend(count, Slots.free(t), Slots.free(next), cap_n, spent, total)
  small : N.lt(Nat.mul(1n+count, w), limit) = Account.next_room(count, Slots.free(next), cap_n, w, limit, total2, cap)
  next_size : {U32.to_nat(U32.add(used, width)) == Nat.mul(1n+count, w) : Nat} = Account.sum_exact(used, width, count, limit, modulus, packed, small)
  next_total : {Nat.add(1n+count, Slots.free(next)) == cap_n : Nat} =
    (%N.add_succ(count, Slots.free(next)) : {_ == cap_n : Nat}; total2)
  Has{1n+count, next_size, next_total, A.set_shape(d, t, i, ptr, for_set), O.put(U32.is_eq(i, j), i, j, d, t, used, count, w, {==}, for_owner, hd, hi, hj, packed, owner)}

def enter(empty: Bool, +i: U32, +j: U32, +used: U32, +width: U32, +d: Nat, +t: A.Tree, +limit: Nat,
    e: {U32.is_eq(A.get(t, i), 0) == empty : Bool}, modulus: {L.pow2(32n) == limit : Nat},
    cap: N.lt(Nat.mul(L.pow2(d), U32.to_nat(width)), limit), hd: N.lt(d, 32n),
    hi: N.lt(U32.to_nat(i), L.pow2(d)), hj: N.lt(U32.to_nat(j), L.pow2(d)), state: Ledger<R.Reserved{t, used}, width, d, j>) ->
    Ledger<R.claim(empty, i, width, used, t), width, d, j>:
  match empty state:
    case False{} h: h
    case True{} Has{count, packed, total, shape, owner}:
      grow(i, j, used, width, d, t, limit, modulus, cap, e, hd, hi, hj, count, packed, total, A.shape_copy(d, t, shape), owner)

def reserve(long: Bool, +msb: Bool, +root: U32, +max: U32, +len: U32, +code: U32, +d: Nat, +j: U32, +t: A.Tree, +used: U32, +limit: Nat,
    modulus: {L.pow2(32n) == limit : Nat}, cap: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), limit), hd: N.lt(d, 32n),
    hi: Lookup.root_bound(long, d, B.prefix(msb, root, len, code)), hj: N.lt(U32.to_nat(j), L.pow2(d)),
    state: Ledger<R.Reserved{t, used}, R.size(root, max), d, j>) -> Ledger<R.reserve(long, msb, root, max, len, code, t, used), R.size(root, max), d, j>:
  match long:
    case False{}: state
    case True{}:
      +i = B.prefix(msb, root, len, code)
      enter(U32.is_eq(A.get(t, i), 0), i, j, used, R.size(root, max), d, t, limit, {==}, modulus, cap, hd, hi, hj, state)

def run(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, +r: R.Layout, +d: Nat, +j: U32, +limit: Nat,
    +modulus: {L.pow2(32n) == limit : Nat}, +cap: N.lt(Nat.mul(L.pow2(d), U32.to_nat(R.size(root, max))), limit), +hd: N.lt(d, 32n),
    +hj: N.lt(U32.to_nat(j), L.pow2(d)), bounds: Lookup.bounded(es, msb, root, d), state: Ledger<r, R.size(root, max), d, j>) ->
    Ledger<Plan.run(es, msb, root, max, r), R.size(root, max), d, j>:
  match es r:
    case Nil{} R.Reserved{t, used}: state
    case Con{B.Encoding{s, +len, +code}, tail} R.Reserved{+t, +used}:
      (hi, rest) = bounds
      +long = U32.is_gt(len, root)
      +next = R.reserve(long, msb, root, max, len, code, t, used)
      after : Ledger<next, R.size(root, max), d, j> = reserve(long, msb, root, max, len, code, d, j, t, used, limit, modulus, cap, hd, hi, hj, state)
      run(tail, msb, root, max, next, d, j, limit, modulus, cap, hd, hj, rest, after)

def copy(+r: R.Layout, +width: U32, +d: Nat, +j: U32, state: Ledger<r, width, d, j>) ->
    Ledger<r, width, d, j> & Ledger<r, width, d, j>:
  Has{+count, +packed, +total, sh, +owner} = state
  +t = F.tree(r)
  Lookup.carry(d, t, Ledger<r, width, d, j> & Ledger<r, width, d, j>, A.shape_copy(d, t, sh),
    s1 => s2 => (Has{count, packed, total, s1, owner}, Has{count, packed, total, s2, owner}))
