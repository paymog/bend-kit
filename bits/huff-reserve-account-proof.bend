import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-count-nat-proof.bend as WordProof
import ./huff-reserve-proof.bend as R
import ./huff-root-slots-proof.bend as Slots

def used(r: R.Layout) -> U32:
  R.Reserved{t, w} = r
  w

# Allocated blocks plus empty root entries account for exactly the root capacity.
type Account<-t: A.Tree, -used: U32, -width: U32, -capacity: Nat> is Data:
  Blocks{claimed: Nat, packed: {U32.to_nat(used) == Nat.mul(claimed, U32.to_nat(width)) : Nat}, slots: {Nat.add(claimed, Slots.free(t)) == capacity : Nat}}

def start(+d: Nat, +width: U32) -> Account<A.zeros(d), 0, width, L.pow2(d)>:
  Blocks{0n, {==}, Slots.full(d)}

def next_room(+count: Nat, +left: Nat, +cap: Nat, +w: Nat, +limit: Nat, slots: {Nat.add(count, 1n+left) == cap : Nat}, bound: N.lt(Nat.mul(cap, w), limit)) ->
    N.lt(Nat.mul(1n+count, w), limit):
  +k : Nat = 1n+Nat.add(count, left)
  +e = Equal.trans(Nat, k, Nat.add(count, 1n+left), cap,
    Equal.sym(Nat, Nat.add(count, 1n+left), k, N.add_succ(count, left)), slots)
  N.lt_of_le_of_lt(Nat.mul(1n+count, w), Nat.mul(cap, w), limit,
    N.mul_le_mul_right(1n+count, cap, w, (%e : N.le(1n+count, _); N.le_add_right(1n+count, left))), bound)

def sum_exact(+base: U32, +width: U32, +count: Nat, +limit: Nat, modulus: {L.pow2(32n) == limit : Nat},
    packed: {U32.to_nat(base) == Nat.mul(count, U32.to_nat(width)) : Nat}, small: N.lt(Nat.mul(1n+count, U32.to_nat(width)), limit)) ->
    {U32.to_nat(U32.add(base, width)) == Nat.mul(1n+count, U32.to_nat(width)) : Nat}:
  +w = U32.to_nat(width)
  +mid = Nat.add(U32.to_nat(base), w)
  +end = Nat.mul(1n+count, w)
  +e = Equal.trans(Nat, mid, Nat.add(Nat.mul(count, w), w), end,
    Equal.cong(Nat, Nat, x => Nat.add(x, w), U32.to_nat(base), Nat.mul(count, w), packed), N.add_comm(Nat.mul(count, w), w))
  Equal.trans(Nat, U32.to_nat(U32.add(base, width)), mid, end,
    WordProof.add(base, width, limit, modulus, (%Equal.sym(Nat, mid, end, e) : N.lt(_, limit); small)), e)

def spend(+count: Nat, +left: Nat, +after: Nat, +cap: Nat, spent: {left == 1n+after : Nat}, slots: {Nat.add(count, left) == cap : Nat}) ->
    {Nat.add(count, 1n+after) == cap : Nat}:
  Equal.trans(Nat, Nat.add(count, 1n+after), Nat.add(count, left), cap,
    Equal.cong(Nat, Nat, n => Nat.add(count, n), 1n+after, left, Equal.sym(Nat, left, 1n+after, spent)), slots)

def advance(+t: A.Tree, +i: U32, +base: U32, +width: U32, +cap: Nat, +limit: Nat, modulus: {L.pow2(32n) == limit : Nat},
    once: {U32.is_eq(A.get(t, i), 0) == True{} : Bool}, bound: N.lt(Nat.mul(cap, U32.to_nat(width)), limit), h: Account<t, base, width, cap>) ->
    Account<A.set(t, i, R.pointer(base)), U32.add(base, width), width, cap>:
  Blocks{+count, +packed, +slots} = h
  +t2 = A.set(t, i, R.pointer(base))
  +w = U32.to_nat(width)
  +spent = Slots.consume(t, i, R.pointer(base), once, Slots.flag(U32.is_eq(R.pointer(base), 0), base, {==}))
  +eq = spend(count, Slots.free(t), Slots.free(t2), cap, spent, slots)
  +small = next_room(count, Slots.free(t2), cap, w, limit, eq, bound)
  Blocks{1n+count, sum_exact(base, width, count, limit, modulus, packed, small),
    Equal.trans(Nat, Nat.add(1n+count, Slots.free(t2)), Nat.add(count, 1n+Slots.free(t2)), cap,
      Equal.sym(Nat, Nat.add(count, 1n+Slots.free(t2)), 1n+Nat.add(count, Slots.free(t2)), N.add_succ(count, Slots.free(t2))), eq)}
