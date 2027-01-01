import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./field-proof.bend as F
import ./huff-count-nat-proof.bend as W

def next(+v: U32) -> U32:
  U32.shrn(U32.add(v, 1), 1n)

def rem(+v: U32) -> Nat:
  Word.to_nat(32n, F.low(32n, 1n, F.word(U32.add(v, 1))))

def rem_small(+v: U32) -> N.lt(rem(v), 2n):
  F.low_lt(32n, 1n, F.word(U32.add(v, 1)))

def twice(+q: Nat) -> {Nat.mul(q, 2n) == Nat.double(q) : Nat}:
  Equal.trans(Nat, Nat.mul(q, 2n), Nat.add(q, q), Nat.double(q), N.mul_two(q),
    Equal.sym(Nat, Nat.double(q), Nat.add(q, q), N.double_eq_add(q)))

def pieces(+a: U32) -> {Nat.add(Nat.mul(F.high(32n, 1n, F.word(a)), 2n), Word.to_nat(32n, F.low(32n, 1n, F.word(a)))) == U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}: F.low_high(32n, 1n, w)

def split(+v: U32, +limit: Nat, modulus: {L.pow2(32n) == limit : Nat}, h: N.lt(1n+U32.to_nat(v), limit)) ->
    {Nat.add(Nat.double(U32.to_nat(next(v))), rem(v)) == 1n+U32.to_nat(v) : Nat}:
  +a = U32.add(v, 1)
  +w = F.word(a)
  +q = F.high(32n, 1n, w)
  %Equal.sym(Nat, U32.to_nat(next(v)), q, F.shrn_high(1n, a)) : {Nat.add(Nat.double(_), rem(v)) == 1n+U32.to_nat(v) : Nat}
  %twice(q) : {Nat.add(_, rem(v)) == 1n+U32.to_nat(v) : Nat}
  Equal.trans(Nat, Nat.add(Nat.mul(q, 2n), rem(v)), U32.to_nat(a), 1n+U32.to_nat(v), pieces(a), W.inc(v, limit, modulus, h))

def restore(+x: Nat, +q: Nat, +r: Nat, e: {Nat.add(Nat.double(q), r) == 1n+x : Nat}, small: N.lt(r, 2n)) -> N.le(x, Nat.double(q)):
  +z = Nat.double(q)
  +upper = N.add_le_add_left(r, 1n, z, N.le_of_lt_succ(r, 1n, small))
  N.le_of_lt_succ(x, z, N.lt_of_lt_of_le(x, 1n+x, 1n+z, N.lt_succ_of_le(x, x, N.le_refl(x)),
    (%e : N.le(_, 1n+z); %N.add_comm(z, 1n) : N.le(Nat.add(z, r), _); upper)))

def upper_go(gt: Bool, +x: Nat, +q: Nat, +r: Nat, +b: Nat, test: {Nat.is_lt(b, q) == gt : Bool},
    e: {Nat.add(Nat.double(q), r) == 1n+x : Nat}, room: N.le(x, Nat.double(b))) -> N.le(q, b):
  match gt:
    case False{}:
      N.le_of_not_lt(b, q, test)
    case True{}:
      +h : Nat = 1n+Nat.double(b)
      +d = Nat.double(q)
      +m = Nat.add(d, r)
      +gtb = N.succ_le_of_lt(b, q, test)
      +mono = N.double_le_double(1n+b, q, gtb)
      +bad = N.lt_of_lt_of_le(h, d, h,
        N.lt_of_lt_of_le(h, Nat.double(1n+b), d, N.lt_succ_of_le(h, h, N.le_refl(h)), mono),
        N.le_trans(d, m, h, N.le_add_right(d, r), (%Equal.sym(Nat, m, 1n+x, e) : N.le(_, h); N.add_le_add_left(x, Nat.double(b), 1n, room))))
      Empty.absurd(N.le(q, b), N.lt_irrefl(h)(bad))

def upper(+x: Nat, +q: Nat, +r: Nat, +b: Nat, e: {Nat.add(Nat.double(q), r) == 1n+x : Nat}, room: N.le(x, Nat.double(b))) -> N.le(q, b):
  upper_go(Nat.is_lt(b, q), x, q, r, b, {==}, e, room)
