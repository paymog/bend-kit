import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./blob-normalize-proof.bend as Span

def le_trans(+a: U32, +b: U32, +c: U32, ab: {U32.is_le(a, b) == True{} : Bool}, bc: {U32.is_le(b, c) == True{} : Bool}) ->
    {U32.is_le(a, c) == True{} : Bool}:
  %L.u32_le_nat_sym(a, c) : {_ == True{} : Bool}
  N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    (%Equal.sym(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), U32.is_le(a, b), L.u32_le_nat_sym(a, b)) : {_ == True{} : Bool}; ab),
    (%Equal.sym(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(c)), U32.is_le(b, c), L.u32_le_nat_sym(b, c)) : {_ == True{} : Bool}; bc))

def fits(+n: U32, +cap: U32, +max: U32, +pad: U32, cap_room: {U32.is_le(cap, U32.sub(max, pad)) == True{} : Bool},
    pad_room: {U32.is_le(pad, max) == True{} : Bool}, within: {U32.is_le(n, cap) == True{} : Bool}) -> {B.fits(max, n, pad) == True{} : Bool}:
  +rest = le_trans(n, cap, U32.sub(max, pad), within, cap_room)
  %Equal.sym(Bool, U32.is_le(pad, max), True{}, pad_room) : {Bool.and(_, U32.is_le(n, U32.sub(max, pad))) == True{} : Bool}
  rest

def slack(+n: U32, +max: U32, +pad: U32, ep: {U32.to_nat(pad) == 4n : Nat}, h: {B.fits(max, n, pad) == True{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(n), 3n), U32.to_nat(max)):
  +a = U32.to_nat(n)
  +b = U32.to_nat(max)
  N.lt_of_succ_le(Nat.add(a, 3n), b,
    (%N.add_succ(a, 3n) : N.le(_, b)
     %ep : N.le(Nat.add(a, _), b)
     Span.fit(max, n, pad, h)))

def wide(+max: U32) -> N.le(U32.to_nat(max), L.pow2(32n)):
  N.le_of_lt(U32.to_nat(max), L.pow2(32n), L.u32_to_nat_lt(max))
