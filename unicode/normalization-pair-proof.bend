import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./unicode.bend as U
import ./normalization-jamo-proof.bend as J
import ./normalization-constants-proof.bend as C

def upper(+a: U32, hi: Maybe<&2, U32>) -> Data:
  match hi:
    case None{}: Unit
    case Some{b}: {U32.is_lt(a, b) == True{} : Bool}

def no_lower(+a: U32) -> {U32.is_lt(a, 0) == False{} : Bool}:
  J.not_lt_word(a, 0, N.zero_le(U32.to_nat(a)))

def next(+lo: U32, +hi: U32, no: {L.carry(32n, C.word(lo), C.word(1), False{}) == False{} : Bool}, e: {U32.add(lo, 1) == hi : U32}) ->
    {U32.to_nat(hi) == 1n+U32.to_nat(lo) : Nat}:
  +l = U32.to_nat(lo)
  +h = U32.to_nat(hi)
  +sum : {Nat.add(l, 1n) == h : Nat} = C.add(lo, 1, hi, no, e)
  Equal.trans(Nat, h, Nat.add(l, 1n), 1n+l, Equal.sym(Nat, Nat.add(l, 1n), h, sum),
    Equal.trans(Nat, Nat.add(l, 1n), 1n+Nat.add(l, 0n), 1n+l, N.add_succ(l, 0n), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(l, 0n), l, N.add_zero(l))))

def singleton(+a: U32, +lo: U32, +hi: U32, above: {U32.is_lt(a, lo) == False{} : Bool}, below: {U32.is_lt(a, hi) == True{} : Bool},
    interval: {U32.to_nat(hi) == 1n+U32.to_nat(lo) : Nat}) -> {a == lo : U32}:
  +a0 = U32.to_nat(a)
  +l = U32.to_nat(lo)
  L.u32_to_nat_inj(a, lo, N.le_antisymm(a0, l,
    N.le_of_lt_succ(a0, l, (%interval : N.lt(a0, _); J.lt(a, hi, below))), J.lower(a, lo, above)))

def Verified(+a: U32, +b: U32, r: Maybe<&2, U32>) -> Data:
  match r:
    case None{}: Unit
    case Some{+v}: {U.decomp(v) == String.append(U.decomp(a), U.decomp(b)) : String}

def literal(+a: U32, +lo: U32, +hi: U32, +b: U32, +v: U32,
    above: {U32.is_lt(a, lo) == False{} : Bool}, below: {U32.is_lt(a, hi) == True{} : Bool},
    interval: {U32.to_nat(hi) == 1n+U32.to_nat(lo) : Nat}, exact: Verified(lo, b, Some{v})) -> Verified(a, b, Some{v}):
  %Equal.sym(U32, a, lo, singleton(a, lo, hi, above, below, interval)) : Verified(_, b, Some{v})
  exact

def select(+a: U32, +b: U32, +lo: U32, +hi: U32, +r: Maybe<&2, U32>,
    above: {U32.is_lt(b, lo) == False{} : Bool}, below: {U32.is_lt(b, hi) == True{} : Bool},
    interval: {U32.to_nat(hi) == 1n+U32.to_nat(lo) : Nat}, exact: Verified(a, lo, r)) -> Verified(a, b, r):
  %Equal.sym(U32, b, lo, singleton(b, lo, hi, above, below, interval)) : Verified(a, _, r)
  exact
