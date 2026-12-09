import Base
import ./hpack-integer-proof.bend as Integer
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def capacity(n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+p: Nat.mul(capacity(p), 128n)

def Room(+n: Nat, +rem: U32, active: Bool) -> Type:
  match n active:
    case 0n True{}: Empty
    case 1n+p True{}: MNat.lt(U32.to_nat(rem), capacity(1n+p))
    case _ False{}: {U32.to_nat(rem) == 0n : Nat}

def small.cmp(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({False{} == True{} : Bool}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, h)))
    case GT{}: Empty.absurd({False{} == True{} : Bool}, MBool.false_ne_true()(Equal.sym(Bool, True{}, False{}, h)))

def small(+rem: U32, stop: {U32.is_ge(rem, 128) == False{} : Bool}) -> MNat.lt(U32.to_nat(rem), 128n):
  %Equal.sym(Cmp, Nat.cmp(U32.to_nat(rem), 128n), U32.cmp(rem, 128), Lemmas.u32_cmp_nat_sym(rem, 128)) : {Cmp.is_lt(_) == True{} : Bool}
  small.cmp(U32.cmp(rem, 128), stop)

def stops.cmp(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(h))
    case GT{}: Empty.absurd({True{} == False{} : Bool}, MBool.false_ne_true()(h))

def stops(+rem: U32, h: MNat.lt(U32.to_nat(rem), 128n)) -> {U32.is_ge(rem, 128) == False{} : Bool}:
  %Lemmas.u32_cmp_nat_sym(rem, 128) : {Cmp.is_ge(_) == False{} : Bool}
  stops.cmp(Nat.cmp(U32.to_nat(rem), 128n), h)

def halves(+rem: U32, +cap: Nat, fits: MNat.lt(U32.to_nat(rem), Nat.mul(cap, 128n))) -> MNat.lt(U32.to_nat(U32.shrn(rem, 7n)), cap):
  %Equal.sym(Nat, U32.to_nat(U32.shrn(rem, 7n)), Nat.div(U32.to_nat(rem), 128n), Integer.quotient(rem)) : MNat.lt(_, cap)
  +raw = U32.to_nat(rem)
  MNat.lt_of_not_le(cap, Nat.div(raw, 128n), Equal.trans(Bool, Nat.is_le(cap, Nat.div(raw, 128n)), Nat.is_le(Nat.mul(cap, 128n), raw), False{},
    MNat.le_div_iff_mul_le(cap, raw, 127n), MNat.not_le_of_lt(raw, Nat.mul(cap, 128n), fits)))

def end.zero(+rem: U32, small: MNat.lt(U32.to_nat(rem), 128n)) -> {U32.to_nat(U32.shrn(rem, 7n)) == 0n : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.shrn(rem, 7n)), Nat.div(U32.to_nat(rem), 128n), Integer.quotient(rem)) : {_ == 0n : Nat}
  MNat.div_eq_zero_of_le(U32.to_nat(rem), 127n, MNat.le_of_lt_succ(U32.to_nat(rem), 127n, small))

def next(+n: Nat, active: Bool, +rem: U32, flag: {U32.is_ge(rem, 128) == active : Bool}, fits: MNat.lt(U32.to_nat(rem), capacity(1n+n))) ->
    Room(n, U32.shrn(rem, 7n), active):
  match n active:
    case _ False{}:
      end.zero(rem, small(rem, flag))
    case 0n True{}:
      MBool.false_ne_true()(Equal.trans(Bool, False{}, U32.is_ge(rem, 128), True{},
        Equal.sym(Bool, U32.is_ge(rem, 128), False{}, stops(rem, fits)), flag))
    case 1n+p True{}:
      halves(rem, capacity(1n+p), fits)
