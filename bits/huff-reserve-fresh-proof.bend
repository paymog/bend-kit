import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-block-proof.bend as Block
import ./huff-reserve-proof.bend as R
import ./huff-reserve-frame-proof.bend as F
import ./huff-reserve-owner-proof.bend as O
import ./huff-secondary-index-proof.bend as Index

def Apart(+a: U32, +b: U32) -> Type:
  {a == b : U32} -> {U32.is_eq(a, 0) == False{} : Bool} -> Empty

def old_base_lt(+base: U32, +used: U32, +rank: Nat, +count: Nat, +width: Nat,
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, old: {U32.to_nat(base) == Nat.mul(rank, width) : Nat},
    earlier: N.lt(rank, count), positive: N.lt(0n, width)) -> N.lt(U32.to_nat(base), U32.to_nat(used)):
  %Equal.sym(Nat, U32.to_nat(base), Nat.mul(rank, width), old) : N.lt(_, U32.to_nat(used))
  %Equal.sym(Nat, U32.to_nat(used), Nat.mul(count, width), packed) : N.lt(Nat.mul(rank, width), _)
  %N.add_zero(Nat.mul(rank, width)) : N.lt(_, Nat.mul(count, width))
  Block.allocated(rank, count, width, 0n, earlier, positive)

def decode_conflict(+base: U32, +used: U32, +cap: Nat, +actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, +safe: N.lt(U32.to_nat(used), cap),
    +old: N.lt(U32.to_nat(base), U32.to_nat(used)), eq: {R.pointer(used) == R.pointer(base) : U32}) -> Empty:
  +og = R.pointer(base)
  +nw = R.pointer(used)
  +a = U32.shrn(og, 5n)
  +b = U32.shrn(nw, 5n)
  +unpacked_new = Index.decode_base(nw, used, cap, actual, {==}, safe)
  +unpacked_old = Index.decode_base(og, base, cap, actual, {==}, N.lt_trans(U32.to_nat(base), U32.to_nat(used), cap, old, safe))
  words : {base == used : U32} = Equal.trans(U32, base, b, used,
    Equal.trans(U32, base, a, b, Equal.sym(U32, a, base, unpacked_old), Equal.cong(U32, U32, v => U32.shrn(v, 5n), og, nw, Equal.sym(U32, nw, og, eq))), unpacked_new)
  clash : N.lt(U32.to_nat(used), U32.to_nat(used)) = (%words : N.lt(U32.to_nat(_), U32.to_nat(used)); old)
  N.lt_irrefl(U32.to_nat(used))(clash)

def fresh(+word: U32, +used: U32, +count: Nat, +width: Nat, +cap: Nat,
    actual: {L.pow2(U32.to_nat(27)) == cap : Nat}, safe: N.lt(U32.to_nat(used), cap),
    packed: {U32.to_nat(used) == Nat.mul(count, width) : Nat}, positive: N.lt(0n, width), owner: O.Owner<word, count, width>,
    eq: {R.pointer(used) == word : U32}) -> Empty:
  match owner:
    case O.Free{empty}:
      F.nonzero(used, Equal.trans(U32, R.pointer(used), word, 0, eq, empty))
    case O.Live{rank, +base, ptr, previous, earlier}:
      decode_conflict(base, used, cap, actual, safe, old_base_lt(base, used, rank, count, width, packed, previous, earlier, positive),
        Equal.trans(U32, R.pointer(used), word, R.pointer(base), eq, ptr))
