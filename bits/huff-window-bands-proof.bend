import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./huff-bands-proof.bend as Bands
import ./huff-kraft.bend as K

# At the lookup width, a code owns a half-open interval of suffixes.
def suffix(+p: Nat, +code: Nat, +r: Nat, h: N.lt(r, L.pow2(p))) ->
    N.le(K.scale(p, code), Nat.add(K.scale(p, code), r)) &
    N.lt(Nat.add(K.scale(p, code), r), K.scale(p, 1n+code)):
  +lo = K.scale(p, code)
  +one = K.scale(p, 1n)
  (N.le_add_right(lo, r),
    (%Equal.sym(Nat, K.scale(p, 1n+code), Nat.add(one, lo), K.scale_add(p, 1n, code)) : N.lt(Nat.add(lo, r), _)
     %N.add_comm(lo, one) : N.lt(Nat.add(lo, r), _)
     N.add_lt_add_left(r, one, lo,
       (%Equal.sym(Nat, one, L.pow2(p), Equal.trans(Nat, one, Nat.mul(1n, L.pow2(p)), L.pow2(p), K.scale_pow(p, 1n), N.one_mul(L.pow2(p)))) : N.lt(r, _); h))))

def exclude(+a: Nat, +b: Nat, +w: Nat, left: N.lt(w, a), between: N.le(a, b), right: N.le(b, w)) -> Empty:
  N.lt_irrefl(w)(N.lt_of_lt_of_le(w, a, w, left, N.le_trans(a, b, w, between, right)))

def same_width(+l: Nat, +short: Nat, +long: Nat, +window: Nat,
    ordered: N.lt(short, long), lo: N.lt(window, K.scale(l, 1n+short)), hi: N.le(K.scale(l, long), window)) -> Empty:
  exclude(K.scale(l, 1n+short), K.scale(l, long), window, lo, K.scale_le(l, 1n+short, long, N.succ_le_of_lt(short, long, ordered)), hi)

def mixed_width(~S: Data, ~count: S -> Nat -> Nat, +gap: Nat, +l: Nat, +p: Nat, +s: S, +r: Nat, +t: Nat, +window: Nat,
    valid: N.lt(r, count(s, l)),
    lo: N.lt(window, K.scale(1n+Nat.add(gap, p), 1n+Nat.add(Bands.start(~S, ~count, l, s), r))),
    hi: N.le(K.scale(p, Nat.add(Bands.start(~S, ~count, 1n+Nat.add(gap, l), s), t)), window)) -> Empty:
  +a = K.scale(1n+Nat.add(gap, p), 1n+Nat.add(Bands.start(~S, ~count, l, s), r))
  +e = K.scale(1n+Nat.add(gap, p), Bands.finish(~S, ~count, l, s))
  +first = Bands.start(~S, ~count, 1n+Nat.add(gap, l), s)
  +b = K.scale(p, Nat.add(first, t))
  exclude(a, b, window, lo, N.le_trans(a, e, b, Bands.within(~S, ~count, l, 1n+Nat.add(gap, p), s, r, valid),
    N.le_trans(e, K.scale(p, first), b, Bands.bands(~S, ~count, gap, l, p, s), K.scale_le(p, first, Nat.add(first, t), N.le_add_right(first, t)))), hi)
