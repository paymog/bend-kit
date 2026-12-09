import Base
import ./hpack.bend as Hp
import ./hpack-integer-fuel.bend as Fuel
import ./hpack-integer-advance.bend as Advance
import ./hpack-integer-measure.bend as Measure
import ./hpack-integer-guard.bend as Guard
import ./hpack-continuation-proof.bend as Continue
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def Reads(s: String, -c: Hp.Cursor, -end: Hp.Cursor) -> Type:
  match s:
    case SNil{}:
      {c == end : Hp.Cursor}
    case SCon{Chr{+w}, tail}:
      &next: Hp.Cursor -> {Hp.take(c) == Some{(next, w)} : Maybe<&1, Hp.Cursor & U32>} & Reads(tail, next, end)

def Shifts(n: Nat, +shift: U32) -> Type:
  match n:
    case 0n: Unit
    case 1n+p:
      {U32.to_nat(U32.add(shift, 7)) == Nat.add(7n, U32.to_nat(shift)) : Nat} & Shifts(p, U32.add(shift, 7))

def last(+acc: U32, +rem: U32, +shift: U32, +target: U32, -c: Hp.Cursor, -end: Hp.Cursor,
    zero: {U32.to_nat(rem) == 0n : Nat},
    invariant: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat},
    finished: {c == end : Hp.Cursor}) ->
    {Some{(c, acc)} == Some{(end, target)} : Maybe<&1, Hp.Cursor & U32>}:
  %finished : {Some{(c, acc)} == Some{(_, target)} : Maybe<&1, Hp.Cursor & U32>}
  %Advance.finish(acc, rem, shift, target, zero, invariant) :
    {Some{(c, acc)} == Some{(c, _)} : Maybe<&1, Hp.Cursor & U32>}
  {==}

def fit(+acc: U32, +rem: U32, +shift: U32, +target: U32, +top: U32, +max_eq: {top == 4294967295 : U32},
    invariant: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat}) ->
    {U32.is_le(U32.and(rem, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))) == True{} : Bool}:
  %max_eq : {U32.is_le(U32.and(rem, 127), U32.shrn(U32.sub(_, acc), U32.to_nat(shift))) == True{} : Bool}
  Guard.at(U32.and(rem, 127), acc, top, U32.to_nat(shift),
    Measure.fit(acc, rem, Lemmas.pow2(U32.to_nat(shift)), target, top, max_eq, invariant))

def round(+n: Nat, +active: Bool, +rem: U32, +acc: U32, +shift: U32, +target: U32, +top: U32, +lim: Nat, -c: Hp.Cursor, -end: Hp.Cursor,
    +max_eq: {top == 4294967295 : U32}, room: Fuel.Room(n, rem, active), shifts: Shifts(n, shift),
    +upper: MNat.lt(U32.to_nat(target), lim), +width: MNat.le(lim, Lemmas.pow2(32n)),
    +invariant: {Measure.before(acc, rem, Lemmas.pow2(U32.to_nat(shift))) == U32.to_nat(target) : Nat},
    read: Reads(Hp.integer.tail(n, rem, active), c, end)) ->
    {Hp.integer.done(n, active, c, shift, acc) == Some{(end, target)} : Maybe<&1, Hp.Cursor & U32>}:
  match n active:
    case 0n False{}: last(acc, rem, shift, target, c, end, room, invariant, read)
    case 0n True{}: Empty.absurd({None{} == Some{(end, target)} : Maybe<&1, Hp.Cursor & U32>}, room)
    case 1n+p False{}: last(acc, rem, shift, target, c, end, room, invariant, read)
    case 1n+ +p True{}:
      (inc, ms) = shifts
      (next, (byte, rest)) = read
      +more = U32.is_ge(rem, 128)
      +count = Advance.count(acc, rem, shift)
      +step = U32.add(shift, 7)
      safe : {U32.is_le(U32.and(rem, 127), U32.shrn(U32.sub(4294967295, acc), U32.to_nat(shift))) == True{} : Bool} =
        fit(acc, rem, shift, target, top, max_eq, invariant)
      one : {Hp.integer.done(1n+p, True{}, c, shift, acc) == Hp.integer.done(p, more, next, step, count) : Maybe<&1, Hp.Cursor & U32>} =
        Continue.step(p, rem, acc, shift, c, next, byte, safe)
      %Equal.sym(Maybe<&1, Hp.Cursor & U32>, Hp.integer.done(1n+p, True{}, c, shift, acc), Hp.integer.done(p, more, next, step, count), one) :
        {_ == Some{(end, target)} : Maybe<&1, Hp.Cursor & U32>}
      round(p, more, U32.shrn(rem, 7n), count, step, target, top, lim, next, end, max_eq,
        Fuel.next(p, more, rem, {==}, room), ms, upper, width, Advance.step(acc, rem, shift, target, lim, invariant, inc, upper, width), rest)
