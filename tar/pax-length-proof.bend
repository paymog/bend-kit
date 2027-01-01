import Base
import ./tar.bend as Tar
import ./pax-decimal-proof.bend as Dec
import ./pax-width-proof.bend as W
import ../bytes/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def room(+v: U32, +k: U32, +max: U32, small: {U32.is_le(k, max) == True{} : Bool}, h: {U32.is_le(v, U32.sub(max, k)) == True{} : Bool}) ->
    N.lt(Nat.add(U32.to_nat(v), U32.to_nat(k)), L.pow2(32n)):
  +a = U32.to_nat(v)
  +b = U32.to_nat(k)
  +m = U32.to_nat(max)
  +x = U32.to_nat(U32.sub(max, k))
  +ab = Nat.add(a, b)
  +xb = Nat.add(x, b)
  +eq : {xb == m : Nat} =
    (%N.add_comm(b, x) : {_ == m : Nat}; L.u32_sub_prefix(max, k, m, W.le_nat(k, max, small), {==}))
  N.lt_of_le_of_lt(ab, xb, L.pow2(32n), N.add_le_add_right(a, x, b, W.le_nat(v, U32.sub(max, k), h)),
    (%Equal.sym(Nat, xb, m, eq) : N.lt(_, L.pow2(32n)); L.u32_to_nat_lt(max)))

def shifted_le(+a: U32, +b: U32, +k: U32, +max: U32, +h: {U32.is_le(a, b) == True{} : Bool},
    +small: {U32.is_le(k, max) == True{} : Bool}, +hroom: {U32.is_le(b, U32.sub(max, k)) == True{} : Bool}) ->
    {U32.is_le(U32.add(a, k), U32.add(b, k)) == True{} : Bool}:
  +ak = U32.add(a, k)
  +bk = U32.add(b, k)
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  +kn = U32.to_nat(k)
  +ae = L.u32_add_nat(a, k, room(a, k, max, small, W.le_trans(a, b, U32.sub(max, k), h, hroom)))
  +be = L.u32_add_nat(b, k, room(b, k, max, small, hroom))
  Dec.le.word(ak, bk,
    (%Equal.sym(Nat, U32.to_nat(ak), Nat.add(an, kn), ae) : N.le(_, U32.to_nat(bk));
     %Equal.sym(Nat, U32.to_nat(bk), Nat.add(bn, kn), be) : N.le(Nat.add(an, kn), _);
     N.add_le_add_right(an, bn, kn, W.le_nat(a, b, h))))

def before_shift(+a: U32, +k: U32, +max: U32, small: {U32.is_le(k, max) == True{} : Bool}, h: {U32.is_le(a, U32.sub(max, k)) == True{} : Bool}) ->
    {U32.is_le(a, U32.add(a, k)) == True{} : Bool}:
  +an = U32.to_nat(a)
  +kn = U32.to_nat(k)
  Dec.le.word(a, U32.add(a, k),
    (%Equal.sym(Nat, U32.to_nat(U32.add(a, k)), Nat.add(an, kn), L.u32_add_nat(a, k, room(a, k, max, small, h))) : N.le(an, _);
     N.le_add_right(an, kn)))

def le_of_not_lt(+a: U32, +b: U32, h: {U32.is_lt(b, a) == False{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Dec.le.word(a, b, N.le_of_not_lt(U32.to_nat(b), U32.to_nat(a),
    (%L.u32_is_lt_nat(b, a) : {_ == False{} : Bool}; h)))

def le_of_lt_next(+a: U32, +b: U32, +max: U32, small: {U32.is_le(1, max) == True{} : Bool}, hroom: {U32.is_le(b, U32.sub(max, 1)) == True{} : Bool},
    h: {U32.is_lt(a, U32.add(b, 1)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  +an = U32.to_nat(a)
  +bn = U32.to_nat(b)
  +e = L.u32_add_nat(b, 1, room(b, 1, max, small, hroom))
  Dec.le.word(a, b, N.le_of_lt_succ(an, bn,
    (%N.add_comm(bn, 1n) : N.lt(an, _);
     %e : N.lt(an, _); W.lt_nat(a, U32.add(b, 1), h))))

def provisional(+base: U32) -> U32:
  U32.add(base, Tar.digits(base))

def total(+base: U32) -> U32:
  U32.add(base, Tar.digits(provisional(base)))

def Fixed(+base: U32) -> Type:
  {total(base) == U32.add(base, Tar.digits(total(base))) : U32}

def fixed(+b: U32, +d: U32, +e: U32,
    b_width: {Tar.digits(b) == d : U32}, p_width: {Tar.digits(U32.add(b, d)) == e : U32}, f_width: {Tar.digits(U32.add(b, e)) == e : U32}) -> Fixed(b):
  %Equal.sym(U32, Tar.digits(b), d, b_width) :
    {U32.add(b, Tar.digits(U32.add(b, _))) == U32.add(b, Tar.digits(U32.add(b, Tar.digits(U32.add(b, _))))) : U32}
  %Equal.sym(U32, Tar.digits(U32.add(b, d)), e, p_width) :
    {U32.add(b, _) == U32.add(b, Tar.digits(U32.add(b, _))) : U32}
  %Equal.sym(U32, Tar.digits(U32.add(b, e)), e, f_width) : {U32.add(b, e) == U32.add(b, _) : U32}
  {==}

def same(+b: U32, +d: U32, b_width: {Tar.digits(b) == d : U32}, +p_width: {Tar.digits(U32.add(b, d)) == d : U32}) -> Fixed(b):
  fixed(b, d, d, b_width, p_width, p_width)

def stable(+f: Nat, +extra: Nat, +b: U32, +lo: U32, +cut: U32, +hi: U32, +max: U32,
    +low: {W.enough(f, lo) == True{} : Bool}, +high: {U32.is_lt(D.divide(f, hi), 10) == True{} : Bool}, +fuel: {Nat.add(f, extra) == 9n : Nat},
    +lo_b: {U32.is_le(lo, b) == True{} : Bool}, +b_cut: {U32.is_le(b, cut) == True{} : Bool},
    cut_hi: {U32.is_le(cut, hi) == True{} : Bool}, shifted_hi: {U32.is_le(U32.add(cut, W.Plus(f, 1)), hi) == True{} : Bool},
    +small: {U32.is_le(W.Plus(f, 1), max) == True{} : Bool}, +fits: {U32.is_le(cut, U32.sub(max, W.Plus(f, 1))) == True{} : Bool}) -> Fixed(b):
  +d = W.Plus(f, 1)
  +p = U32.add(b, d)
  +cut_end = U32.add(cut, d)
  same(b, d,
    W.interval(f, extra, lo, b, hi, low, high, lo_b, W.le_trans(b, cut, hi, b_cut, cut_hi), fuel),
    W.interval(f, extra, lo, p, hi, low, high,
      W.le_trans(lo, b, p, lo_b, before_shift(b, d, max, small, W.le_trans(b, cut, U32.sub(max, d), b_cut, fits))),
      W.le_trans(p, cut_end, hi, shifted_le(b, cut, d, max, b_cut, small, fits), shifted_hi), fuel))

def shifted_width(+f: Nat, +extra: Nat, +b: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32, +d: U32, +max: U32,
    low2: W.Lower(f, lo2), high2: {U32.is_lt(D.divide(f, hi2), 10) == True{} : Bool}, fuel: {Nat.add(f, extra) == 9n : Nat},
    lo_b: {U32.is_le(lo, b) == True{} : Bool}, +b_hi: {U32.is_le(b, hi) == True{} : Bool},
    shifted_lo: {U32.is_le(lo2, U32.add(lo, d)) == True{} : Bool}, shifted_hi: {U32.is_le(U32.add(hi, d), hi2) == True{} : Bool},
    +small: {U32.is_le(d, max) == True{} : Bool}, +fits: {U32.is_le(hi, U32.sub(max, d)) == True{} : Bool}) ->
    {Tar.digits(U32.add(b, d)) == W.Plus(f, 1) : U32}:
  +p = U32.add(b, d)
  W.interval(f, extra, lo2, p, hi2, low2, high2,
    W.le_trans(lo2, U32.add(lo, d), p, shifted_lo,
      shifted_le(lo, b, d, max, lo_b, small, W.le_trans(b, hi, U32.sub(max, d), b_hi, fits))),
    W.le_trans(p, U32.add(hi, d), hi2, shifted_le(b, hi, d, max, b_hi, small, fits), shifted_hi), fuel)

def cross(+f: Nat, +extra: Nat, +extra2: Nat, +b: U32, +lo: U32, +cut: U32, +hi: U32, +lo2: U32, +hi2: U32, +max: U32,
    low: W.Lower(f, lo), high: {U32.is_lt(D.divide(f, hi), 10) == True{} : Bool}, fuel: {Nat.add(f, extra) == 9n : Nat},
    +low2: {W.enough(1n+f, lo2) == True{} : Bool}, +high2: {U32.is_lt(D.divide(1n+f, hi2), 10) == True{} : Bool}, +fuel2: {Nat.add(1n+f, extra2) == 9n : Nat},
    lo_b: {U32.is_le(lo, b) == True{} : Bool}, +above_cut: {U32.is_le(U32.add(cut, 1), b) == True{} : Bool}, +b_hi: {U32.is_le(b, hi) == True{} : Bool},
    next_lo: {U32.is_le(lo2, U32.add(U32.add(cut, 1), W.Plus(f, 1))) == True{} : Bool},
    next_hi: {U32.is_le(U32.add(hi, W.Plus(f, 1)), hi2) == True{} : Bool},
    final_lo: {U32.is_le(lo2, U32.add(U32.add(cut, 1), W.Plus(1n+f, 1))) == True{} : Bool},
    final_hi: {U32.is_le(U32.add(hi, W.Plus(1n+f, 1)), hi2) == True{} : Bool},
    small: {U32.is_le(W.Plus(f, 1), max) == True{} : Bool}, fits: {U32.is_le(hi, U32.sub(max, W.Plus(f, 1))) == True{} : Bool},
    small2: {U32.is_le(W.Plus(1n+f, 1), max) == True{} : Bool}, fits2: {U32.is_le(hi, U32.sub(max, W.Plus(1n+f, 1))) == True{} : Bool}) -> Fixed(b):
  +d = W.Plus(f, 1)
  +e = W.Plus(1n+f, 1)
  +from = U32.add(cut, 1)
  fixed(b, d, e,
    W.interval(f, extra, lo, b, hi, low, high, lo_b, b_hi, fuel),
    shifted_width(1n+f, extra2, b, from, hi, lo2, hi2, d, max, low2, high2, fuel2, above_cut, b_hi, next_lo, next_hi, small, fits),
    shifted_width(1n+f, extra2, b, from, hi, lo2, hi2, e, max, low2, high2, fuel2, above_cut, b_hi, final_lo, final_hi, small2, fits2))

type Band<-f: Nat, -extra: Nat, -extra2: Nat, -lo: U32, -cut: U32, -hi: U32, -lo2: U32, -hi2: U32, -max: U32> is Type:
  PaxBand{
    low: W.Lower(f, lo), high: {U32.is_lt(D.divide(f, hi), 10) == True{} : Bool}, fuel: {Nat.add(f, extra) == 9n : Nat},
    low2: {W.enough(1n+f, lo2) == True{} : Bool}, high2: {U32.is_lt(D.divide(1n+f, hi2), 10) == True{} : Bool}, fuel2: {Nat.add(1n+f, extra2) == 9n : Nat},
    adjacent: {U32.add(hi, 1) == lo2 : U32},
    one: {U32.is_le(1, max) == True{} : Bool},
    hi1: {U32.is_le(hi, U32.sub(max, 1)) == True{} : Bool},
    cut1: {U32.is_le(cut, U32.sub(max, 1)) == True{} : Bool},
    cut_hi: {U32.is_le(cut, hi) == True{} : Bool}, stay: {U32.is_le(U32.add(cut, W.Plus(f, 1)), hi) == True{} : Bool},
    stable_fit: {U32.is_le(cut, U32.sub(max, W.Plus(f, 1))) == True{} : Bool},
    next_lo: {U32.is_le(lo2, U32.add(U32.add(cut, 1), W.Plus(f, 1))) == True{} : Bool},
    next_hi: {U32.is_le(U32.add(hi, W.Plus(f, 1)), hi2) == True{} : Bool},
    final_lo: {U32.is_le(lo2, U32.add(U32.add(cut, 1), W.Plus(1n+f, 1))) == True{} : Bool},
    final_hi: {U32.is_le(U32.add(hi, W.Plus(1n+f, 1)), hi2) == True{} : Bool},
    small: {U32.is_le(W.Plus(f, 1), max) == True{} : Bool}, fits: {U32.is_le(hi, U32.sub(max, W.Plus(f, 1))) == True{} : Bool},
    small2: {U32.is_le(W.Plus(1n+f, 1), max) == True{} : Bool}, fits2: {U32.is_le(hi, U32.sub(max, W.Plus(1n+f, 1))) == True{} : Bool}
  }

def within(done: Bool, +f: Nat, +extra: Nat, +extra2: Nat, +b: U32, +lo: U32, +cut: U32, +hi: U32, +lo2: U32, +hi2: U32, +max: U32,
    side: {U32.is_lt(b, U32.add(cut, 1)) == done : Bool}, upper: {U32.is_lt(b, lo2) == True{} : Bool},
    lo_b: {U32.is_le(lo, b) == True{} : Bool}, band: Band<f, extra, extra2, lo, cut, hi, lo2, hi2, max>) -> Fixed(b):
  match done band:
    case True{} PaxBand{low, high, fuel, _, _, _, _, one, _, cut1, cut_hi, stay, stable_fit, _, _, _, _, small, _, _, _}:
      stable(f, extra, b, lo, cut, hi, max, low, high, fuel, lo_b, le_of_lt_next(b, cut, max, one, cut1, side), cut_hi, stay, small, stable_fit)
    case False{} PaxBand{low, high, fuel, low2, high2, fuel2, adjacent, one, hi1, _, _, _, _, next_lo, next_hi, final_lo, final_hi, small, fits, small2, fits2}:
      b_hi = le_of_lt_next(b, hi, max, one, hi1, (%Equal.sym(U32, U32.add(hi, 1), lo2, adjacent) : {U32.is_lt(b, _) == True{} : Bool}; upper))
      cross(f, extra, extra2, b, lo, cut, hi, lo2, hi2, max, low, high, fuel, low2, high2, fuel2, lo_b,
        le_of_not_lt(U32.add(cut, 1), b, side), b_hi, next_lo, next_hi, final_lo, final_hi, small, fits, small2, fits2)

def band_if(hit: Bool, +f: Nat, +extra: Nat, +extra2: Nat, +b: U32, +lo: U32, +cut: U32, +hi: U32, +lo2: U32, +hi2: U32,
    cmp: {U32.is_lt(b, lo2) == hit : Bool}, lo_b: {U32.is_le(lo, b) == True{} : Bool},
    band: Band<f, extra, extra2, lo, cut, hi, lo2, hi2, 4294967295>, next: {U32.is_le(lo2, b) == True{} : Bool} -> Fixed(b)) -> Fixed(b):
  match hit:
    case True{}: within(U32.is_lt(b, U32.add(cut, 1)), f, extra, extra2, b, lo, cut, hi, lo2, hi2, 4294967295, {==}, cmp, lo_b, band)
    case False{}: next(le_of_not_lt(lo2, b, cmp))

def band(+f: Nat, +extra: Nat, +extra2: Nat, +b: U32, +lo: U32, +cut: U32, +hi: U32, +lo2: U32, +hi2: U32,
    lo_b: {U32.is_le(lo, b) == True{} : Bool},
    evidence: Band<f, extra, extra2, lo, cut, hi, lo2, hi2, 4294967295>, next: {U32.is_le(lo2, b) == True{} : Bool} -> Fixed(b)) -> Fixed(b):
  band_if(U32.is_lt(b, lo2), f, extra, extra2, b, lo, cut, hi, lo2, hi2, {==}, lo_b, evidence, next)
