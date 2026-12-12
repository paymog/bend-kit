import Base
import ./tar.bend as Tar
import ./block-pad-proof.bend as Pad
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def biased_fit(+o: Nat, +d: Nat, +p: Nat, +bias: Nat, +reserve: Nat, +limit: Nat,
    +hd: N.le(d, p), +hb: N.le(bias, reserve), fit: N.lt(Nat.add(o, Nat.add(reserve, p)), limit)) ->
    N.lt(Nat.add(Nat.add(o, d), bias), limit):
  +r = Nat.add(reserve, p)
  +sum : N.le(Nat.add(d, bias), r) =
    (%N.add_comm(p, reserve) : N.le(Nat.add(d, bias), _);
     N.add_le_add(d, bias, p, reserve, hd, hb))
  %Equal.sym(Nat, Nat.add(Nat.add(o, d), bias), Nat.add(o, Nat.add(d, bias)), N.add_assoc(o, d, bias)) : N.lt(_, limit)
  N.lt_of_le_of_lt(Nat.add(o, Nat.add(d, bias)), Nat.add(o, r), limit, N.add_le_add_left(Nat.add(d, bias), r, o, sum), fit)

def add_fits(+a: U32, +b: U32, fit: N.lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), L.pow2(32n))) ->
    {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  L.u32_add_nat(a, b, fit)

def rounded_bound(+k: Nat, +o: Nat, +n: U32, +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat},
    fits: N.lt(Nat.add(Nat.add(o, U32.to_nat(n)), k), L.pow2(32n))) ->
    N.lt(Nat.add(o, U32.to_nat(Tar.pad(n))), L.pow2(32n)):
  +x = U32.to_nat(n)
  +limit = L.pow2(32n)
  +sum = Nat.add(x, k)
  +end : N.lt(Nat.add(o, sum), limit) =
    (%N.add_assoc(o, x, k) : N.lt(_, limit); fits)
  +small : N.lt(sum, limit) =
    N.lt_of_le_of_lt(sum, Nat.add(o, sum), limit, N.le_add_left(sum, o), end)
  %Equal.sym(Nat, U32.to_nat(Tar.pad(n)), Pad.rounded(k, x), Pad.pad_nat(k, n, scale, bias, small)) :
    N.lt(Nat.add(o, _), limit)
  N.lt_of_le_of_lt(Nat.add(o, Pad.rounded(k, x)), Nat.add(o, sum), limit,
    N.add_le_add_left(Pad.rounded(k, x), sum, o, N.div_mul_le_self(sum, 1n+k)), end)

def frame_end(+k: Nat, +o: U32, +d: U32, +q: Nat,
    +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat},
    align: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat},
    +fits: N.lt(Nat.add(Nat.add(U32.to_nat(o), U32.to_nat(d)), k), L.pow2(32n))) ->
    {Tar.pad(U32.add(o, d)) == U32.add(o, Tar.pad(d)) : U32} &
    {U32.to_nat(Tar.pad(U32.add(o, d))) == Nat.add(U32.to_nat(o), U32.to_nat(Tar.pad(d))) : Nat}:
  +e = Pad.pad_add(k, o, d, q, scale, bias, align, fits)
  +end = Tar.pad(U32.add(o, d))
  +p = Tar.pad(d)
  +bound : N.lt(Nat.add(U32.to_nat(o), U32.to_nat(p)), L.pow2(32n)) =
    rounded_bound(k, U32.to_nat(o), d, scale, bias, fits)
  (e, (%Equal.sym(U32, end, U32.add(o, p), e) : {U32.to_nat(_) == Nat.add(U32.to_nat(o), U32.to_nat(p)) : Nat}; add_fits(o, p, bound)))

def padded_multiple(+k: Nat, +n: U32,
    scale: {L.pow2(9n) == 1n+k : Nat}, bias: {U32.to_nat(511) == k : Nat}, fit: N.lt(Nat.add(U32.to_nat(n), k), L.pow2(32n))) ->
    &q: Nat -> {U32.to_nat(Tar.pad(n)) == Nat.mul(q, 1n+k) : Nat}:
  (Nat.div(Nat.add(U32.to_nat(n), k), 1n+k), Pad.pad_nat(k, n, scale, bias, fit))
