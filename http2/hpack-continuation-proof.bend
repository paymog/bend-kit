import Base
import ./hpack.bend as Hp
import ./hpack-integer-proof.bend as Integer
import ./hpack-integer-guard.bend as Guard
import ./hpack-digit-proof.bend as Digit
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def untag(+n: Nat, +more: Bool, +rem: U32, +acc: U32, +shift: U32, -c: Hp.Cursor, -next: Hp.Cursor,
    +low: {U32.and(Digit.head(rem, more), 127) == U32.and(rem, 127) : U32},
    cont: {U32.is_ne(U32.and(Digit.head(rem, more), 128), 0) == more : Bool},
    read: {Hp.take(c) == Some{(next, Digit.head(rem, more))} : Maybe<&1, Hp.Cursor & U32>},
    check: {U32.is_le(U32.and(rem, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))) == True{} : Bool}) ->
    {Hp.integer.done(1n+n, True{}, c, shift, acc) == Hp.integer.done(n, more, next, U32.add(shift, 7),
      U32.add(acc, U32.shln(U32.and(rem, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}:
  %cont : {Hp.integer.done(1n+n, True{}, c, shift, acc) == Hp.integer.done(n, _, next, U32.add(shift, 7),
      U32.add(acc, U32.shln(U32.and(rem, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}
  %low : {Hp.integer.done(1n+n, True{}, c, shift, acc) == Hp.integer.done(n, U32.is_ne(U32.and(Digit.head(rem, more), 128), 0), next,
      U32.add(shift, 7), U32.add(acc, U32.shln(_, U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}
  Integer.next(n, c, next, Digit.head(rem, more), shift, acc, read,
    (%Equal.sym(U32, U32.and(Digit.head(rem, more), 127), U32.and(rem, 127), low) :
      {U32.is_le(_, U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))) == True{} : Bool}; check))

def step(+n: Nat, +rem: U32, +acc: U32, +shift: U32, -c: Hp.Cursor, -next: Hp.Cursor,
    read: {Hp.take(c) == Some{(next, Digit.head(rem, U32.is_ge(rem, 128)))} : Maybe<&1, Hp.Cursor & U32>},
    fits: MNat.le(Nat.add(U32.to_nat(acc), Nat.mul(U32.to_nat(U32.and(rem, 127)), Lemmas.pow2(U32.to_nat(shift)))), U32.to_nat(4294967295))) ->
    {Hp.integer.done(1n+n, True{}, c, shift, acc) == Hp.integer.done(n, U32.is_ge(rem, 128), next, U32.add(shift, 7),
      U32.add(acc, U32.shln(U32.and(rem, 127), U32.to_nat(shift)))) : Maybe<&1, Hp.Cursor & U32>}:
  +more = U32.is_ge(rem, 128)
  untag(n, more, rem, acc, shift, c, next, Digit.digit(more, rem), Digit.cont(more, rem), read,
    Guard.at(U32.and(rem, 127), acc, 4294967295, U32.to_nat(shift), fits))
