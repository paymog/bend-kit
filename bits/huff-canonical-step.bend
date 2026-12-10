import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as MB
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-kraft.bend as K
import ./huff-bands-proof.bend as Bands
import ./huff-step-arithmetic.bend as Arith
import ./huff-next-proof.bend as Next

def more_code(+q: Nat, +first: Nat, +count: Nat, +left: Nat, +limit: Nat,
    ok: N.le(count, left), h: N.lt(K.scale(1n+q, Nat.add(first, left)), limit)) -> N.lt(Nat.double(Nat.add(first, count)), limit):
  +budget = Nat.double(Nat.add(first, left))
  Arith.room_sum(first, count, left, limit, ok,
    N.lt_of_le_of_lt(budget, K.scale(q, budget), limit, K.scale_ge(q, budget), h))

def more_slots(+q: Nat, +first: Nat, +count: Nat, +left: Nat, +limit: Nat,
    h: N.lt(K.scale(1n+q, Nat.add(first, left)), limit)) -> N.lt(Nat.double(Nat.sub(left, count)), limit):
  +budget = Nat.double(Nat.add(first, left))
  +want = Nat.double(Nat.sub(left, count))
  N.lt_of_le_of_lt(want, K.scale(q, budget), limit, N.le_trans(want, budget, K.scale(q, budget),
    N.double_le_double(Nat.sub(left, count), Nat.add(first, left), N.le_trans(Nat.sub(left, count), left, Nat.add(first, left),
      N.sub_le(left, count), N.le_add_left(left, first))), K.scale_ge(q, budget)), h)

type Advance<-q: Nat, -code: U32, -count: U32, -slots: U32, -limit: Nat> is Data:
  ExactAdvance{code_nat: {U32.to_nat(U32.shln(U32.add(code, count), 1n)) == Nat.double(Nat.add(U32.to_nat(code), U32.to_nat(count))) : Nat},
    slots_nat: {U32.to_nat(U32.mul(U32.sub(slots, count), 2)) == Nat.double(Nat.sub(U32.to_nat(slots), U32.to_nat(count))) : Nat},
    room: N.lt(K.scale(q, Nat.add(U32.to_nat(U32.shln(U32.add(code, count), 1n)), U32.to_nat(U32.mul(U32.sub(slots, count), 2)))), limit)}

def exact(+q: Nat, +code: U32, +count: U32, +slots: U32, +limit: Nat, +width: {L.pow2(32n) == limit : Nat},
    +ok: N.le(U32.to_nat(count), U32.to_nat(slots)), +h: N.lt(K.scale(1n+q, Nat.add(U32.to_nat(code), U32.to_nat(slots))), limit)) ->
    Advance<q, code, count, slots, limit>:
  +c = U32.to_nat(code)
  +v = U32.to_nat(count)
  +left = U32.to_nat(slots)
  +a = U32.to_nat(U32.shln(U32.add(code, count), 1n))
  +b = U32.to_nat(U32.mul(U32.sub(slots, count), 2))
  +next_code = Nat.double(Nat.add(c, v))
  +next_slots = Nat.double(Nat.sub(left, v))
  +ea = Arith.shift_sum(code, count, limit, width, more_code(q, c, v, left, limit, ok, h))
  +eb = Next.next_slots(slots, count, limit, width, ok, more_slots(q, c, v, left, limit, h))
  ExactAdvance{ea, eb,
    (%Equal.sym(Nat, a, next_code, ea) : N.lt(K.scale(q, Nat.add(_, b)), limit)
     %Equal.sym(Nat, b, next_slots, eb) : N.lt(K.scale(q, Nat.add(next_code, _)), limit)
     %Equal.sym(Nat, Nat.add(next_code, next_slots), Nat.double(Nat.add(c, left)), Arith.conserve(c, v, left, ok)) : N.lt(K.scale(q, _), limit)
     h)}

def accept_head(~S: Data, ~counts: S -> Nat -> Nat, +f: Nat, +s: S, +q: Nat, +left: Nat,
    ok: {K.accept(~S, ~counts, 1n+f, s, q, left) == True{} : Bool}) -> N.le(counts(s, q), left):
  MB.eq_true_of_and_left(Nat.is_le(counts(s, q), left), K.accept(~S, ~counts, f, s, 1n+q, Nat.double(Nat.sub(left, counts(s, q)))), ok)

def accept_tail(~S: Data, ~counts: S -> Nat -> Nat, +f: Nat, +s: S, +q: Nat, +left: Nat,
    ok: {K.accept(~S, ~counts, 1n+f, s, q, left) == True{} : Bool}) ->
    {K.accept(~S, ~counts, f, s, 1n+q, Nat.double(Nat.sub(left, counts(s, q)))) == True{} : Bool}:
  MB.eq_true_of_and_right(Nat.is_le(counts(s, q), left), K.accept(~S, ~counts, f, s, 1n+q, Nat.double(Nat.sub(left, counts(s, q)))), ok)

def start_next(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +q: Nat, +l: Nat, +code: U32, +count: U32,
    ec: {U32.to_nat(code) == Bands.start(~S, ~counts, q, s) : Nat}, ev: {U32.to_nat(count) == counts(s, q) : Nat}, el: {l == 1n+q : Nat},
    ea: {U32.to_nat(U32.shln(U32.add(code, count), 1n)) == Nat.double(Nat.add(U32.to_nat(code), U32.to_nat(count))) : Nat}) ->
    {U32.to_nat(U32.shln(U32.add(code, count), 1n)) == Bands.start(~S, ~counts, l, s) : Nat}:
  +a = U32.to_nat(U32.shln(U32.add(code, count), 1n))
  %Equal.sym(Nat, l, 1n+q, el) : {a == Bands.start(~S, ~counts, _, s) : Nat}
  %ev : {a == Nat.double(Nat.add(Bands.start(~S, ~counts, q, s), _)) : Nat}
  %ec : {a == Nat.double(Nat.add(_, U32.to_nat(count))) : Nat}
  ea

def next_balance(~S: Data, ~counts: S -> Nat -> Nat, +s: S, +q: Nat, +left: Nat, ok: N.le(counts(s, q), left),
    b: {Nat.add(Bands.start(~S, ~counts, q, s), left) == L.pow2(q) : Nat}) ->
    {Nat.add(Bands.start(~S, ~counts, 1n+q, s), Nat.double(Nat.sub(left, counts(s, q)))) == L.pow2(1n+q) : Nat}:
  +first = Bands.start(~S, ~counts, q, s)
  +c = counts(s, q)
  Equal.trans(Nat, Nat.add(Nat.double(Nat.add(first, c)), Nat.double(Nat.sub(left, c))), Nat.double(Nat.add(first, left)), Nat.double(L.pow2(q)),
    Arith.conserve(first, c, left, ok), Equal.cong(Nat, Nat, Nat.double, Nat.add(first, left), L.pow2(q), b))

def band_fits(~S: Data, ~counts: S -> Nat -> Nat, delta: Nat, f: Nat, +s: S, +q: Nat, +left: Nat, here: N.lt(delta, f),
    balance: {Nat.add(Bands.start(~S, ~counts, q, s), left) == L.pow2(q) : Nat},
    +accept: {K.accept(~S, ~counts, f, s, q, left) == True{} : Bool}) ->
    N.le(Bands.finish(~S, ~counts, Nat.add(delta, q), s), L.pow2(Nat.add(delta, q))):
  match delta f:
    case _ 0n:
      Empty.absurd(N.le(Bands.finish(~S, ~counts, Nat.add(delta, q), s), L.pow2(Nat.add(delta, q))), N.lt_zero(delta)(here))
    case 0n 1n+ +p:
      +first = Bands.start(~S, ~counts, q, s)
      %balance : N.le(Bands.finish(~S, ~counts, q, s), _)
      N.add_le_add_left(counts(s, q), left, first, accept_head(~S, ~counts, p, s, q, left, accept))
    case 1n+ +d 1n+ +p:
      %N.add_succ(d, q) : N.le(Bands.finish(~S, ~counts, _, s), L.pow2(_))
      band_fits(~S, ~counts, d, p, s, 1n+q, Nat.double(Nat.sub(left, counts(s, q))), here,
        next_balance(~S, ~counts, s, q, left, accept_head(~S, ~counts, p, s, q, left, accept), balance),
        accept_tail(~S, ~counts, p, s, q, left, accept))
