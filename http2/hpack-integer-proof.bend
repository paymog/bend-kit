import Base
import ./hpack.bend as Hp
import ../bits/field-proof.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def digit(+w: U32) -> {U32.to_nat(U32.and(w, 127)) == Nat.mod(U32.to_nat(w), 128n) : Nat}:
  Bits.mask_mod(w, 7, {==})

def quotient(+w: U32) -> {U32.to_nat(U32.shrn(w, 7n)) == Nat.div(U32.to_nat(w), 128n) : Nat}:
  Bits.shrn_nat(w, 7n)

def split(+w: U32) ->
    {Nat.add(U32.to_nat(U32.and(w, 127)), Nat.mul(128n, U32.to_nat(U32.shrn(w, 7n)))) == U32.to_nat(w) : Nat}:
  %Equal.sym(Nat, U32.to_nat(U32.and(w, 127)), Nat.mod(U32.to_nat(w), 128n), digit(w)) :
    {Nat.add(_, Nat.mul(128n, U32.to_nat(U32.shrn(w, 7n)))) == U32.to_nat(w) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32.shrn(w, 7n)), Nat.div(U32.to_nat(w), 128n), quotient(w)) :
    {Nat.add(Nat.mod(U32.to_nat(w), 128n), Nat.mul(128n, _)) == U32.to_nat(w) : Nat}
  MNat.mod_add_div(U32.to_nat(w), 128n)

def carry(+acc: Nat, +scale: Nat, +base: Nat, +part: Nat, +rest: Nat) ->
    {Nat.add(acc, Nat.mul(Nat.add(part, Nat.mul(base, rest)), scale)) ==
      Nat.add(Nat.add(acc, Nat.mul(part, scale)), Nat.mul(rest, Nat.mul(base, scale))) : Nat}:
  %Equal.sym(Nat, Nat.mul(Nat.add(part, Nat.mul(base, rest)), scale), Nat.add(Nat.mul(part, scale), Nat.mul(Nat.mul(base, rest), scale)),
      MNat.add_mul(part, Nat.mul(base, rest), scale)) :
    {Nat.add(acc, _) == Nat.add(Nat.add(acc, Nat.mul(part, scale)), Nat.mul(rest, Nat.mul(base, scale))) : Nat}
  %MNat.mul_comm(rest, base) :
    {Nat.add(acc, Nat.add(Nat.mul(part, scale), Nat.mul(_, scale))) ==
      Nat.add(Nat.add(acc, Nat.mul(part, scale)), Nat.mul(rest, Nat.mul(base, scale))) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(rest, base), scale), Nat.mul(rest, Nat.mul(base, scale)), MNat.mul_assoc(rest, base, scale)) :
    {Nat.add(acc, Nat.add(Nat.mul(part, scale), _)) ==
      Nat.add(Nat.add(acc, Nat.mul(part, scale)), Nat.mul(rest, Nat.mul(base, scale))) : Nat}
  MNat.add_assoc_sym(acc, Nat.mul(part, scale), Nat.mul(rest, Nat.mul(base, scale)))

def next(+n: Nat, -c: Hp.Cursor, -next: Hp.Cursor, +byte: U32, +shift: U32, +acc: U32,
    read: {Hp.take(c) == Some{(next, byte)} : Maybe<&1, Hp.Cursor & U32>},
    fits: {U32.is_le(U32.and(byte, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))) == True{} : Bool}) ->
    {Hp.integer.done(1n+n, True{}, c, shift, acc) == Hp.integer.done(n, U32.is_ne(U32.and(byte, 128), 0), next,
      U32.add(shift, 7), U32.add(acc, U32.shln(U32.and(byte, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}:
  %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.take(c), Some{(next, byte)}, read) :
    {Hp.with_taken(Hp.Cursor & U32, _, cursor => +b =>
      Maybe.bind(&1, Unit, Hp.Cursor & U32, Hp.within(U32.is_le(U32.and(b, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift)))), u =>
        Hp.integer.done(n, U32.is_ne(U32.and(b, 128), 0), cursor, U32.add(shift, 7), U32.add(acc, U32.shln(U32.and(b, 127), U32.to_nat(shift)))))) ==
      Hp.integer.done(n, U32.is_ne(U32.and(byte, 128), 0), next, U32.add(shift, 7), U32.add(acc, U32.shln(U32.and(byte, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}
  %Equal.sym(Bool, U32.is_le(U32.and(byte, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))), True{}, fits) :
    {Maybe.bind(&1, Unit, Hp.Cursor & U32, Hp.within(_), u => Hp.integer.done(n, U32.is_ne(U32.and(byte, 128), 0), next,
      U32.add(shift, 7), U32.add(acc, U32.shln(U32.and(byte, 127), U32.to_nat(shift))))) ==
      Hp.integer.done(n, U32.is_ne(U32.and(byte, 128), 0), next, U32.add(shift, 7), U32.add(acc, U32.shln(U32.and(byte, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}
  {==}
