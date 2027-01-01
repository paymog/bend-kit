import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../bits/field-proof.bend as F
import ../bytes/append-proof.bend as Append
import ./crc-walk-proof.bend as W
import ./crc-index-proof.bend as I

def units(+w: U32) -> Nat:
  U32.to_nat(U32.and(w, 1))

def split_bit(w: U32) -> {Nat.add(units(w), Nat.double(U32.to_nat(U32.shrn(w, 1n)))) == U32.to_nat(w) : Nat}:
  match w:
    case U32{WCon{False{}, +t}}:
      +x : U32 = U32{WCon{False{}, t}}
      %Equal.sym(U32, U32.and(x, 1), U32{F.low(32n, 1n, WCon{False{}, t})}, F.and_mask_word(x, 1)) :
        {Nat.add(U32.to_nat(_), Nat.double(U32.to_nat(U32.shrn(x, 1n)))) == Nat.double(Word.to_nat(31n, t)) : Nat}
      Equal.cong(Nat, Nat, n => Nat.double(n), Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), F.pad_nat(31n, t))
    case U32{WCon{True{}, +t}}:
      +x : U32 = U32{WCon{True{}, t}}
      %Equal.sym(U32, U32.and(x, 1), U32{F.low(32n, 1n, WCon{True{}, t})}, F.and_mask_word(x, 1)) :
        {Nat.add(U32.to_nat(_), Nat.double(U32.to_nat(U32.shrn(x, 1n)))) == 1n+Nat.double(Word.to_nat(31n, t)) : Nat}
      Equal.cong(Nat, Nat, n => 1n+Nat.double(n), Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), F.pad_nat(31n, t))

def bit_count(w: U32) -> N.lt(units(w), 2n):
  F.mask_lt(w, 1)

def count4(n: Nat) -> {W.group_count(n) == Nat.double(Nat.double(n)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %count4(p) : {4n+W.group_count(p) == 4n+_ : Nat}
      {==}

def skip_nat(n: Nat, +i: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}, +h: N.lt(Nat.add(W.group_count(n), U32.to_nat(i)), lim)) ->
    {U32.to_nat(W.skip(n, i)) == Nat.add(W.group_count(n), U32.to_nat(i)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      +m = W.group_count(p)
      +j = U32.add(i, 4)
      +k = U32.to_nat(i)
      bnd : N.lt(4n+k, lim) =
        N.lt_of_le_of_lt(4n+k, 4n+Nat.add(m, k), lim, N.add_le_add_left(k, Nat.add(m, k), 4n, Append.le_add_left(k, m)), h)
      +ej : {U32.to_nat(j) == 4n+k : Nat} =
        (%Equal.sym(Nat, U32.to_nat(j), Nat.mod(Nat.add(k, 4n), lim), I.add_at(i, 4, lim, eq)) : {_ == 4n+k : Nat}
         %N.add_comm(4n, k) : {Nat.mod(_, lim) == 4n+k : Nat}
         N.mod_eq_of_lt(4n+k, lim, bnd))
      +sum = N.add_comm(4n, m)
      +total : {Nat.add(m, U32.to_nat(j)) == 4n+Nat.add(m, k) : Nat} =
        (%Equal.sym(Nat, U32.to_nat(j), 4n+k, ej) : {Nat.add(m, _) == 4n+Nat.add(m, k) : Nat}
         %N.add_assoc(m, 4n, k) : {_ == 4n+Nat.add(m, k) : Nat}
         Equal.cong(Nat, Nat, x => Nat.add(x, k), Nat.add(m, 4n), Nat.add(4n, m), Equal.sym(Nat, Nat.add(4n, m), Nat.add(m, 4n), sum)))
      next_bound : N.lt(Nat.add(m, U32.to_nat(j)), lim) =
        (%Equal.sym(Nat, Nat.add(m, U32.to_nat(j)), 4n+Nat.add(m, k), total) : N.lt(_, lim); h)
      Equal.trans(Nat, U32.to_nat(W.skip(p, j)), Nat.add(m, U32.to_nat(j)), 4n+Nat.add(m, k), skip_nat(p, j, lim, eq, next_bound), total)

def add_double(+x: Nat, +a: Nat, +b: Nat) ->
    {Nat.add(x, Nat.double(Nat.add(a, b))) == Nat.add(Nat.double(b), Nat.add(Nat.double(a), x)) : Nat}:
  +p = Nat.double(a)
  +q = Nat.double(b)
  %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(p, q), N.double_add(a, b)) : {Nat.add(x, _) == Nat.add(q, Nat.add(p, x)) : Nat}
  %N.add_assoc(x, p, q) : {_ == Nat.add(q, Nat.add(p, x)) : Nat}
  %Equal.sym(Nat, Nat.add(q, Nat.add(p, x)), Nat.add(Nat.add(p, x), q), N.add_comm(q, Nat.add(p, x))) :
    {Nat.add(Nat.add(x, p), q) == _ : Nat}
  Equal.cong(Nat, Nat, t => Nat.add(t, q), Nat.add(x, p), Nat.add(p, x), N.add_comm(x, p))

def count(+q: U32) ->
    {Nat.add(W.group_count(U32.to_nat(U32.shrn(q, 2n))), Nat.add(Nat.double(units(U32.shrn(q, 1n))), units(q))) == U32.to_nat(q) : Nat}:
  +y = U32.shrn(q, 1n)
  +z = U32.to_nat(U32.shrn(q, 2n))
  +a = units(y)
  +b = units(q)
  %Equal.sym(Nat, W.group_count(z), Nat.double(Nat.double(z)), count4(z)) : {Nat.add(_, Nat.add(Nat.double(a), b)) == U32.to_nat(q) : Nat}
  %add_double(b, a, Nat.double(z)) : {_ == U32.to_nat(q) : Nat}
  %Equal.sym(Nat, Nat.add(a, Nat.double(z)), U32.to_nat(y), split_bit(y)) : {Nat.add(b, Nat.double(_)) == U32.to_nat(q) : Nat}
  split_bit(q)

def midpoint(+q: U32) ->
    {Nat.add(W.group_count(U32.to_nat(U32.shrn(q, 2n))), Nat.double(units(U32.shrn(q, 1n)))) == Nat.double(U32.to_nat(U32.shrn(q, 1n))) : Nat}:
  +y = U32.shrn(q, 1n)
  +z = U32.to_nat(U32.shrn(q, 2n))
  +a = units(y)
  +b = Nat.double(z)
  %Equal.sym(Nat, W.group_count(z), Nat.double(b), count4(z)) : {Nat.add(_, Nat.double(a)) == Nat.double(U32.to_nat(y)) : Nat}
  %split_bit(y) : {Nat.add(Nat.double(b), Nat.double(a)) == Nat.double(_) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), N.double_add(a, b)) :
    {Nat.add(Nat.double(b), Nat.double(a)) == _ : Nat}
  N.add_comm(Nat.double(b), Nat.double(a))

def mul2(+a: Nat) -> {Nat.mul(a, 2n) == Nat.double(a) : Nat}:
  Equal.trans(Nat, Nat.mul(a, 2n), Nat.add(a, a), Nat.double(a), N.mul_two(a), N.double_eq_add_sym(a))

def mul4(+a: Nat) -> {Nat.mul(a, 4n) == Nat.double(Nat.double(a)) : Nat}:
  %N.mul_comm(4n, a) : {_ == Nat.double(Nat.double(a)) : Nat}
  %N.double_mul(2n, a) : {_ == Nat.double(Nat.double(a)) : Nat}
  %N.mul_comm(a, 2n) : {Nat.double(_) == Nat.double(Nat.double(a)) : Nat}
  Equal.cong(Nat, Nat, v => Nat.double(v), Nat.mul(a, 2n), Nat.double(a), mul2(a))

def shift_bound(+k: Nat, +w: U32, +lim: Nat, eq: {L.pow2(32n) == lim : Nat}, h: N.lt(Nat.mul(U32.to_nat(w), L.pow2(k)), lim)) ->
    {U32.to_nat(U32.shln(w, k)) == Nat.mul(U32.to_nat(w), L.pow2(k)) : Nat}:
  +m = Nat.mul(U32.to_nat(w), L.pow2(k))
  F.shln_nat(w, k, (%Equal.sym(Nat, L.pow2(32n), lim, eq) : N.lt(m, _); h))

def within(+q: U32, +lim: Nat, eq: {L.pow2(32n) == lim : Nat}) -> N.lt(U32.to_nat(q), lim):
  %eq : N.lt(U32.to_nat(q), _)
  L.u32_to_nat_lt(q)

def right_room(+x: Nat, +rest: Nat, +n: Nat, +lim: Nat, e: {Nat.add(x, rest) == n : Nat}, h: N.lt(n, lim)) -> N.lt(x, lim):
  N.lt_of_le_of_lt(x, Nat.add(x, rest), lim, N.le_add_right(x, rest),
    (%Equal.sym(Nat, Nat.add(x, rest), n, e) : N.lt(_, lim); h))

def layout(+q: U32, +lim: Nat, +eq: {L.pow2(32n) == lim : Nat}) ->
    {W.skip(U32.to_nat(U32.shrn(q, 2n)), 0) == U32.shln(U32.shrn(q, 2n), 2n) : U32} &
    {U32.to_nat(U32.shln(U32.shrn(q, 1n), 1n)) == Nat.add(W.group_count(U32.to_nat(U32.shrn(q, 2n))), Nat.double(units(U32.shrn(q, 1n)))) : Nat} &
    {U32.to_nat(U32.shln(U32.shrn(q, 2n), 2n)) == W.group_count(U32.to_nat(U32.shrn(q, 2n))) : Nat}:
  +y = U32.shrn(q, 1n)
  +z = U32.shrn(q, 2n)
  +n = U32.to_nat(z)
  +g = W.group_count(n)
  +hi = Nat.double(units(y))
  +lo = units(q)
  +boundary = U32.to_nat(q)
  +room = within(q, lim, eq)
  +total = count(q)
  +first_fit = right_room(g, Nat.add(hi, lo), boundary, lim, total, room)
  +mid_fit = right_room(Nat.add(g, hi), lo, boundary, lim,
    Equal.trans(Nat, Nat.add(Nat.add(g, hi), lo), Nat.add(g, Nat.add(hi, lo)), boundary, N.add_assoc(g, hi, lo), total), room)
  +es : {Nat.mul(n, 4n) == g : Nat} =
    Equal.trans(Nat, Nat.mul(n, 4n), Nat.double(Nat.double(n)), g, mul4(n), Equal.sym(Nat, g, Nat.double(Nat.double(n)), count4(n)))
  +em : {Nat.mul(U32.to_nat(y), 2n) == Nat.add(g, hi) : Nat} =
    Equal.trans(Nat, Nat.mul(U32.to_nat(y), 2n), Nat.double(U32.to_nat(y)), Nat.add(g, hi), mul2(U32.to_nat(y)), Equal.sym(Nat, Nat.add(g, hi), Nat.double(U32.to_nat(y)), midpoint(q)))
  +start : {U32.to_nat(U32.shln(z, 2n)) == g : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.shln(z, 2n)), Nat.mul(n, 4n), g,
      shift_bound(2n, z, lim, eq, (%Equal.sym(Nat, Nat.mul(n, 4n), g, es) : N.lt(_, lim); first_fit)), es)
  +middle : {U32.to_nat(U32.shln(y, 1n)) == Nat.add(g, hi) : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.shln(y, 1n)), Nat.mul(U32.to_nat(y), 2n), Nat.add(g, hi),
      shift_bound(1n, y, lim, eq, (%Equal.sym(Nat, Nat.mul(U32.to_nat(y), 2n), Nat.add(g, hi), em) : N.lt(_, lim); mid_fit)), em)
  before : {U32.to_nat(W.skip(n, 0)) == g : Nat} =
    Equal.trans(Nat, U32.to_nat(W.skip(n, 0)), Nat.add(g, 0n), g,
      skip_nat(n, 0, lim, eq, (%Equal.sym(Nat, Nat.add(g, 0n), g, N.add_zero(g)) : N.lt(_, lim); first_fit)), N.add_zero(g))
  (L.u32_to_nat_inj(W.skip(n, 0), U32.shln(z, 2n), Equal.trans(Nat, U32.to_nat(W.skip(n, 0)), g, U32.to_nat(U32.shln(z, 2n)), before, Equal.sym(Nat, U32.to_nat(U32.shln(z, 2n)), g, start))), middle, start)
