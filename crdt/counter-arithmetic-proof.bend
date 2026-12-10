import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool
import ../lemmas/lemmas.bend as Lemmas

# Keep the U32 ceiling symbolic while doing arithmetic (bendlang/bend#1071).
def word_fits(+a: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}) -> MNat.lt(U32.to_nat(a), limit):
  %e : MNat.lt(U32.to_nat(a), _)
  Lemmas.u32_to_nat_lt(a)

def sum(+a: U32, +b: U32) -> Nat:
  Nat.add(U32.to_nat(a), U32.to_nat(b))

def below(+n: Nat, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}, h: MNat.lt(n, limit)) -> MNat.lt(n, Lemmas.pow2(32n)):
  %Equal.sym(Nat, Lemmas.pow2(32n), limit, e) : MNat.lt(n, _)
  h

def exact(+a: U32, +b: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}, h: MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit)) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Lemmas.u32_add_nat(a, b, below(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit, e, h))

def remainder_before(+a: Nat, +b: Nat, +limit: Nat, h: MNat.lt(b, limit), split: {Nat.add(limit, Nat.sub(Nat.add(a, b), limit)) == Nat.add(a, b) : Nat}) ->
    MNat.lt(Nat.sub(Nat.add(a, b), limit), a):
  +rest = Nat.sub(Nat.add(a, b), limit)
  MNat.lt_of_add_lt_add_left(limit, rest, a,
    (%Equal.sym(Nat, Nat.add(limit, rest), Nat.add(a, b), split) : MNat.lt(_, Nat.add(limit, a))
     %MNat.add_comm(a, limit) : MNat.lt(Nat.add(a, b), _)
     MNat.add_lt_add_left(b, limit, a, h)))

def overflow_mod(+a: Nat, +b: Nat, +limit: Nat, +ha: MNat.lt(a, limit), +hb: MNat.lt(b, limit), h: MNat.le(limit, Nat.add(a, b))) ->
    MNat.lt(Nat.mod(Nat.add(a, b), limit), a):
  +s = Nat.add(a, b)
  +rest = Nat.sub(s, limit)
  +split = MNat.add_sub_of_le(limit, s, h)
  +lt = remainder_before(a, b, limit, hb, split)
  +hr = MNat.lt_trans(rest, a, limit, lt, ha)
  %split : MNat.lt(Nat.mod(_, limit), a)
  %Equal.sym(Nat, Nat.mod(Nat.add(limit, rest), limit), Nat.mod(rest, limit), MNat.add_mod_left(rest, limit)) : MNat.lt(_, a)
  %Equal.sym(Nat, Nat.mod(rest, limit), rest, MNat.mod_eq_of_lt(rest, limit, hr)) : MNat.lt(_, a)
  lt

def modulus(+a: U32, +b: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}) ->
    {U32.to_nat(U32.add(a, b)) == Nat.mod(Nat.add(U32.to_nat(a), U32.to_nat(b)), limit) : Nat}:
  %e : {U32.to_nat(U32.add(a, b)) == Nat.mod(Nat.add(U32.to_nat(a), U32.to_nat(b)), _) : Nat}
  Lemmas.u32_add_mod(a, b)

def overflow(+a: U32, +b: U32, +limit: Nat, +e: {Lemmas.pow2(32n) == limit : Nat}, h: MNat.le(limit, sum(a, b))) ->
    MNat.lt(U32.to_nat(U32.add(a, b)), U32.to_nat(a)):
  %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), Nat.mod(sum(a, b), limit), modulus(a, b, limit, e)) : MNat.lt(_, U32.to_nat(a))
  overflow_mod(U32.to_nat(a), U32.to_nat(b), limit, word_fits(a, limit, e), word_fits(b, limit, e), h)

def add_guard(fits: Bool, +a: U32, +b: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}, h: {Nat.is_lt(sum(a, b), limit) == fits : Bool}) ->
    {U32.is_le(a, U32.add(a, b)) == fits : Bool}:
  match fits:
    case True{}:
      %Equal.sym(Bool, U32.is_le(a, U32.add(a, b)), Nat.is_le(U32.to_nat(a), U32.to_nat(U32.add(a, b))), Lemmas.u32_is_le_nat(a, U32.add(a, b))) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.add(a, b)), sum(a, b), exact(a, b, limit, e, h)) : {Nat.is_le(U32.to_nat(a), _) == True{} : Bool}
      MNat.le_add_right(U32.to_nat(a), U32.to_nat(b))
    case False{}:
      %Equal.sym(Bool, U32.is_le(a, U32.add(a, b)), Nat.is_le(U32.to_nat(a), U32.to_nat(U32.add(a, b))), Lemmas.u32_is_le_nat(a, U32.add(a, b))) : {_ == False{} : Bool}
      MNat.not_le_of_lt(U32.to_nat(U32.add(a, b)), U32.to_nat(a), overflow(a, b, limit, e, MNat.le_of_not_lt(sum(a, b), limit, h)))

def inc_sum(+a: U32) -> {sum(a, 1) == 1n+U32.to_nat(a) : Nat}:
  MNat.add_comm(U32.to_nat(a), 1n)

def inc_exact(+a: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}, h: MNat.lt(1n+U32.to_nat(a), limit)) ->
    {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  Lemmas.u32_inc_nat(a, (%Equal.sym(Nat, Lemmas.pow2(32n), limit, e) : MNat.lt(1n+U32.to_nat(a), _); h))

def inc_guard(fits: Bool, +a: U32, +limit: Nat, e: {Lemmas.pow2(32n) == limit : Nat}, h: {Nat.is_lt(1n+U32.to_nat(a), limit) == fits : Bool}) ->
    {U32.is_lt(a, U32.inc(a)) == fits : Bool}:
  match fits:
    case True{}:
      %Equal.sym(Bool, U32.is_lt(a, U32.inc(a)), Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.inc(a))), Lemmas.u32_is_lt_nat(a, U32.inc(a))) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), inc_exact(a, limit, e, h)) : {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}
      MNat.lt_succ_self(U32.to_nat(a))
    case False{}:
      +bad : MNat.le(limit, sum(a, 1)) = (%Equal.sym(Nat, sum(a, 1), 1n+U32.to_nat(a), inc_sum(a)) : MNat.le(limit, _); MNat.le_of_not_lt(1n+U32.to_nat(a), limit, h))
      +lower = overflow(a, 1, limit, e, bad)
      %Equal.sym(U32, U32.inc(a), U32.add(a, 1), Equal.sym(U32, U32.add(a, 1), U32.inc(a), Lemmas.u32_add_one(a))) : {U32.is_lt(a, _) == False{} : Bool}
      %Equal.sym(Bool, U32.is_lt(a, U32.add(a, 1)), Nat.is_lt(U32.to_nat(a), U32.to_nat(U32.add(a, 1))), Lemmas.u32_is_lt_nat(a, U32.add(a, 1))) : {_ == False{} : Bool}
      MNat.not_lt_of_le(U32.to_nat(U32.add(a, 1)), U32.to_nat(a), MNat.le_of_lt(U32.to_nat(U32.add(a, 1)), U32.to_nat(a), lower))
