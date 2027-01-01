import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-index-digits-proof.bend as D
import ./huff-reverse-proof.bend as R
import ./huff-bit-list-proof.bend as Bits
import ./huff-reverse-geometry-proof.bend as Rev

def width(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> {List.length(&2, Bool, List.append(&2, Bool, xs, ys)) == Nat.add(List.length(&2, Bool, xs), List.length(&2, Bool, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{+x, +tail}:
      Equal.cong(Nat, Nat, p => 1n+p, List.length(&2, Bool, List.append(&2, Bool, tail, ys)), Nat.add(List.length(&2, Bool, tail), List.length(&2, Bool, ys)), width(tail, ys))

def split(n: Nat, +k: Nat, +v: U32) -> {R.bits(Nat.add(n, k), v) == List.append(&2, Bool, R.bits(n, v), R.bits(k, U32.shrn(v, n))) : List<&2, Bool>}:
  match n:
    case 0n:
      match v:
        case U32{w}: {==}
    case 1n+ +p:
      +u = U32.shrn(v, 1n)
      +x = R.low_bit(v)
      +left = R.bits(Nat.add(p, k), u)
      +tail = R.bits(k, U32.shrn(v, 1n+p))
      +prefix = R.bits(p, u)
      %Equal.sym(U32, U32.shrn(v, 1n+p), U32.shrn(u, p), F.shrn_step(p, v)) : {Con{x, left} == Con{x, List.append(&2, Bool, prefix, R.bits(k, _))} : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, xs => Con{x, xs}, left, List.append(&2, Bool, prefix, R.bits(k, U32.shrn(u, p))), split(p, k, u))

def reverse_append(+xs: List<&2, Bool>, +ys: List<&2, Bool>) ->
    {R.reverse(List.append(&2, Bool, xs, ys), Nil{}) == List.append(&2, Bool, R.reverse(ys, Nil{}), R.reverse(xs, Nil{})) : List<&2, Bool>}:
  +rev = R.reverse(xs, Nil{})
  Equal.trans(List<&2, Bool>, R.reverse(List.append(&2, Bool, xs, ys), Nil{}), R.reverse(ys, rev), List.append(&2, Bool, R.reverse(ys, Nil{}), rev),
    R.split(xs, ys, Nil{}), R.onto(ys, Nil{}, rev))

def split_rev(+lift: Nat, +drop: Nat, +v: U32) ->
    {B.rev(Nat.add(lift, drop), v, 0) == R.eval(List.append(&2, Bool, R.reverse(R.bits(drop, U32.shrn(v, lift)), Nil{}), R.reverse(R.bits(lift, v), Nil{}))) : U32}:
  +lo = R.bits(lift, v)
  +hi = R.bits(drop, U32.shrn(v, lift))
  +bits = R.bits(Nat.add(lift, drop), v)
  %Equal.sym(U32, B.rev(Nat.add(lift, drop), v, 0), R.eval(R.reverse(bits, Nil{})), Rev.to_bits(Nat.add(lift, drop), v)) :
    {_ == R.eval(List.append(&2, Bool, R.reverse(hi, Nil{}), R.reverse(lo, Nil{}))) : U32}
  %Equal.sym(List<&2, Bool>, bits, List.append(&2, Bool, lo, hi), split(lift, drop, v)) :
    {R.eval(R.reverse(_, Nil{})) == R.eval(List.append(&2, Bool, R.reverse(hi, Nil{}), R.reverse(lo, Nil{}))) : U32}
  Equal.cong(List<&2, Bool>, U32, R.eval, R.reverse(List.append(&2, Bool, lo, hi), Nil{}), List.append(&2, Bool, R.reverse(hi, Nil{}), R.reverse(lo, Nil{})), reverse_append(lo, hi))

def high_cat(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +n: Nat, +prefix: {List.length(&2, Bool, xs) == n : Nat},
    +fits: N.le(Nat.add(List.length(&2, Bool, xs), List.length(&2, Bool, ys)), 32n)) ->
    {U32.shrn(R.eval(List.append(&2, Bool, xs, ys)), n) == R.eval(ys) : U32}:
  +all = List.append(&2, Bool, xs, ys)
  +a = List.length(&2, Bool, xs)
  +b = List.length(&2, Bool, ys)
  +v = R.eval(all)
  +q = Bits.value(ys)
  +r = Bits.value(xs)
  +p = L.pow2(n)
  tail_room : N.le(b, 32n) = N.le_trans(b, Nat.add(a, b), 32n, N.le_add_left(b, a), fits)
  full_room : N.le(List.length(&2, Bool, all), 32n) = (%Equal.sym(Nat, List.length(&2, Bool, all), Nat.add(a, b), width(xs, ys)) : N.le(_, 32n); fits)
  num : {Nat.add(Nat.mul(q, p), r) == U32.to_nat(v) : Nat} =
    (%prefix : {Nat.add(Nat.mul(q, L.pow2(_)), r) == U32.to_nat(v) : Nat}
     %Equal.sym(Nat, U32.to_nat(v), Bits.value(all), Bits.eval_nat(all, full_room)) : {Nat.add(Nat.mul(q, L.pow2(a)), r) == _ : Nat}
     Bits.value_cat(xs, ys))
  small : N.lt(r, p) = (%prefix : N.lt(r, L.pow2(_)); Bits.value_small(xs))
  quotient : {q == Nat.div(U32.to_nat(v), p) : Nat} = L.div_unique(p, q, r, U32.to_nat(v), F.pow2_pos(n), small, num)
  L.u32_to_nat_inj(U32.shrn(v, n), R.eval(ys), Equal.trans(Nat, U32.to_nat(U32.shrn(v, n)), q, U32.to_nat(R.eval(ys)),
    Equal.trans(Nat, U32.to_nat(U32.shrn(v, n)), Nat.div(U32.to_nat(v), p), q, F.shrn_nat(v, n), Equal.sym(Nat, q, Nat.div(U32.to_nat(v), p), quotient)),
    Equal.sym(Nat, U32.to_nat(R.eval(ys)), q, Bits.eval_nat(ys, tail_room))))

def high_rev(+v: U32, +keep: Nat, +drop: Nat, fit: N.le(Nat.add(keep, drop), 32n)) ->
    {U32.shrn(B.rev(Nat.add(keep, drop), v, 0), drop) == B.rev(keep, v, 0) : U32}:
  +x = R.reverse(R.bits(drop, U32.shrn(v, keep)), Nil{})
  +y = R.reverse(R.bits(keep, v), Nil{})
  +nx = List.length(&2, Bool, x)
  +ny = List.length(&2, Bool, y)
  +lx : {nx == drop : Nat} = Equal.trans(Nat, nx, List.length(&2, Bool, R.bits(drop, U32.shrn(v, keep))), drop,
    R.reversed_width(R.bits(drop, U32.shrn(v, keep))), R.width(drop, U32.shrn(v, keep)))
  ly : {ny == keep : Nat} = Equal.trans(Nat, ny, List.length(&2, Bool, R.bits(keep, v)), keep, R.reversed_width(R.bits(keep, v)), R.width(keep, v))
  room : N.le(Nat.add(nx, ny), 32n) =
    (%Equal.sym(Nat, nx, drop, lx) : N.le(Nat.add(_, ny), 32n)
     %Equal.sym(Nat, ny, keep, ly) : N.le(Nat.add(drop, _), 32n)
     %N.add_comm(keep, drop) : N.le(_, 32n); fit)
  %Equal.sym(U32, B.rev(Nat.add(keep, drop), v, 0), R.eval(List.append(&2, Bool, x, y)), split_rev(keep, drop, v)) :
    {U32.shrn(_, drop) == B.rev(keep, v, 0) : U32}
  %Equal.sym(U32, B.rev(keep, v, 0), R.eval(y), Rev.to_bits(keep, v)) : {U32.shrn(R.eval(List.append(&2, Bool, x, y)), drop) == _ : U32}
  high_cat(x, y, drop, lx, room)

def low_rev(+v: U32, +len: U32, fit: N.le(U32.to_nat(len), 32n)) -> {B.rev(U32.to_nat(len), D.low(v, len), 0) == B.rev(U32.to_nat(len), v, 0) : U32}:
  +n = U32.to_nat(len)
  +xs = R.bits(n, v)
  +lo = D.low(v, len)
  +projected = R.bits(n, lo)
  low_bits : {projected == xs : List<&2, Bool>} =
    (%Bits.mask(len, v) : {R.bits(n, _) == xs : List<&2, Bool>}; Rev.from_list(xs, n, R.width(n, v), fit))
  %Equal.sym(U32, B.rev(n, lo, 0), R.eval(R.reverse(projected, Nil{})), Rev.to_bits(n, lo)) : {_ == B.rev(n, v, 0) : U32}
  %Equal.sym(U32, B.rev(n, v, 0), R.eval(R.reverse(xs, Nil{})), Rev.to_bits(n, v)) : {R.eval(R.reverse(projected, Nil{})) == _ : U32}
  Equal.cong(List<&2, Bool>, U32, bs => R.eval(R.reverse(bs, Nil{})), projected, xs, low_bits)
