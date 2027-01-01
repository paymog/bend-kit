import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-bands-proof.bend as Bands
import ./huff-long-index-proof.bend as Long
import ./field-proof.bend as Field
import ./huff-index-digits-proof.bend as D
import ./huff-kraft.bend as K
import ./huff-window-bands-proof.bend as Intervals

def Range(+gap: Nat, +code: Nat, +window: Nat) -> Type:
  N.le(K.scale(gap, code), window) & N.lt(window, K.scale(gap, 1n+code))

def at(+window: U32, +gap: U32, +code: U32, match_code: {D.high(window, gap) == code : U32}) -> Range(U32.to_nat(gap), U32.to_nat(code), U32.to_nat(window)):
  +g = U32.to_nat(gap)
  +c = U32.to_nat(code)
  +r = U32.to_nat(D.low(window, gap))
  +n = U32.to_nat(window)
  +sum = Nat.add(K.scale(g, c), r)
  exact : {sum == n : Nat} =
    (%Equal.sym(Nat, K.scale(g, c), Nat.mul(c, L.pow2(g)), K.scale_pow(g, c)) : {Nat.add(_, r) == n : Nat}
     %match_code : {Nat.add(Nat.mul(U32.to_nat(_), L.pow2(g)), r) == n : Nat}; D.divide(window, gap))
  %exact : Range(g, c, _)
  Intervals.suffix(g, c, r, Field.mask_lt(window, gap))

def same(+g: Nat, +x: Nat, +y: Nat, +window: Nat, ordered: N.lt(x, y), ax: Range(g, x, window), ay: Range(g, y, window)) -> Empty:
  (lower_x, upper_x) = ax
  (lower_y, upper_y) = ay
  Intervals.same_width(g, x, y, window, ordered, upper_x, lower_y)

type Distance<-a: Nat, -b: Nat> is Data:
  Gap{pred: Nat, exact: {1n+Nat.add(pred, a) == b : Nat}}

def increase(+a: Nat, +b: Nat, h: Distance<a, b>) -> Distance<1n+a, 1n+b>:
  Gap{+p, e} = h
  Gap{p, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), N.add_succ(p, a)) : {1n+_ == 1n+b : Nat}; Equal.cong(Nat, Nat, n => 1n+n, 1n+Nat.add(p, a), b, e))}

def distance(+a: Nat, +b: Nat, h: N.lt(a, b)) -> Distance<a, b>:
  match a b:
    case _ 0n: Empty.absurd(Distance<a, 0n>, N.lt_zero(a)(h))
    case 0n 1n+ +p:
      Gap{p, Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, N.add_zero(p))}
    case 1n+ +p 1n+ +q:
      increase(p, q, distance(p, q, h))

def gap_sum(+a: U32, +b: U32, +w: U32, +g: Nat, +len_ok: N.le(U32.to_nat(a), U32.to_nat(b)),
    max_ok: N.le(U32.to_nat(b), U32.to_nat(w)), exact: {1n+Nat.add(g, U32.to_nat(a)) == U32.to_nat(b) : Nat}) ->
    {U32.to_nat(U32.sub(w, a)) == 1n+Nat.add(g, U32.to_nat(U32.sub(w, b))) : Nat}:
  +l = U32.to_nat(a)
  +r = U32.to_nat(b)
  +dist = U32.to_nat(U32.sub(b, a))
  +tail = U32.to_nat(U32.sub(w, b))
  +long = U32.to_nat(U32.sub(w, a))
  +sum = Nat.add(tail, dist)
  df : {dist == 1n+g : Nat} =
    N.add_right_cancel(dist, l, 1n+g, Equal.trans(Nat, Nat.add(dist, l), r, Nat.add(1n+g, l), Long.reversed_sum(a, b, len_ok), Equal.sym(Nat, Nat.add(1n+g, l), r, exact)))
  Equal.trans(Nat, long, Nat.add(tail, 1n+g), 1n+Nat.add(g, tail),
    Equal.trans(Nat, long, sum, Nat.add(tail, 1n+g), Equal.sym(Nat, sum, long, Long.widths(a, b, w, len_ok, max_ok)),
      Equal.cong(Nat, Nat, n => Nat.add(tail, n), dist, 1n+g, df)),
    Equal.trans(Nat, Nat.add(tail, 1n+g), 1n+Nat.add(tail, g), 1n+Nat.add(g, tail), N.add_succ(tail, g),
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(tail, g), Nat.add(g, tail), N.add_comm(tail, g))))

def mixed_go(~S: Data, ~count: S -> Nat -> Nat, +s: S, +a: U32, +b: U32, +w: U32, +x: Nat, +y: Nat, +r: Nat, +t: Nat, +window: Nat,
    length: N.le(U32.to_nat(a), U32.to_nat(b)), wide: N.le(U32.to_nat(b), U32.to_nat(w)),
    valid: N.lt(r, count(s, U32.to_nat(a))), val_x: {x == Nat.add(Bands.start(~S, ~count, U32.to_nat(a), s), r) : Nat},
    val_y: {y == Nat.add(Bands.start(~S, ~count, U32.to_nat(b), s), t) : Nat},
    ax: Range(U32.to_nat(U32.sub(w, a)), x, window), ay: Range(U32.to_nat(U32.sub(w, b)), y, window),
    distance: Distance<U32.to_nat(a), U32.to_nat(b)>) -> Empty:
  (lx, ux) = ax
  (ly, uy) = ay
  Gap{+gap, +exact} = distance
  +p = U32.to_nat(U32.sub(w, b))
  +g = U32.to_nat(U32.sub(w, a))
  +l = U32.to_nat(a)
  +k = U32.to_nat(b)
  +end : Nat = 1n+Nat.add(gap, p)
  +code_x = Nat.add(Bands.start(~S, ~count, l, s), r)
  +long : Nat = 1n+Nat.add(gap, l)
  upper : N.lt(window, K.scale(end, 1n+code_x)) =
    (%gap_sum(a, b, w, gap, length, wide, exact) : N.lt(window, K.scale(_, 1n+code_x))
     %val_x : N.lt(window, K.scale(g, 1n+_)); ux)
  lower : N.le(K.scale(p, Nat.add(Bands.start(~S, ~count, long, s), t)), window) =
    (%Equal.sym(Nat, long, k, exact) : N.le(K.scale(p, Nat.add(Bands.start(~S, ~count, _, s), t)), window)
     %val_y : N.le(K.scale(p, _), window); ly)
  Intervals.mixed_width(~S, ~count, gap, l, p, s, r, t, window, valid, upper, lower)

def mixed(~S: Data, ~count: S -> Nat -> Nat, +s: S, +a: U32, +b: U32, +w: U32, +x: Nat, +y: Nat, +r: Nat, +t: Nat, +window: Nat,
    +length: N.lt(U32.to_nat(a), U32.to_nat(b)), wide: N.le(U32.to_nat(b), U32.to_nat(w)),
    valid: N.lt(r, count(s, U32.to_nat(a))), val_x: {x == Nat.add(Bands.start(~S, ~count, U32.to_nat(a), s), r) : Nat},
    val_y: {y == Nat.add(Bands.start(~S, ~count, U32.to_nat(b), s), t) : Nat},
    ax: Range(U32.to_nat(U32.sub(w, a)), x, window), ay: Range(U32.to_nat(U32.sub(w, b)), y, window)) -> Empty:
  mixed_go(~S, ~count, s, a, b, w, x, y, r, t, window, N.le_of_lt(U32.to_nat(a), U32.to_nat(b), length), wide, valid, val_x, val_y, ax, ay,
    distance(U32.to_nat(a), U32.to_nat(b), length))
