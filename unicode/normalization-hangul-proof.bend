import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./unicode.bend as U
import ./normalization-fixed-proof.bend as F
import ./normalization-jamo-proof.bend as J
import ./normalization-constants-proof.bend as C
import ./normalization-syllable-count-proof.bend as Count

def DivMod(+a: U32, +b: U32) -> Type:
  {Nat.add(Nat.mul(U32.to_nat(U32.div(a, b)), U32.to_nat(b)), U32.to_nat(U32.mod(a, b))) == U32.to_nat(a) : Nat} &
    N.lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b))

def mod_bound(+a: U32, +b: U32, divmod: DivMod(a, b)) -> N.lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)):
  (e, small) = divmod
  small

def div_bound(+a: U32, +b: U32, +qmax: Nat, +total: Nat, e: {Nat.mul(qmax, U32.to_nat(b)) == total : Nat},
    limit: N.lt(U32.to_nat(a), total), divmod: DivMod(a, b)) -> N.lt(U32.to_nat(U32.div(a, b)), qmax):
  (exact, mod) = divmod
  +q = U32.to_nat(U32.div(a, b))
  +r = U32.to_nat(U32.mod(a, b))
  +d = U32.to_nat(b)
  +p = Nat.mul(q, d)
  +lower : N.le(p, U32.to_nat(a)) = (%exact : N.le(p, _); N.le_add_right(p, r))
  N.lt_of_mul_lt_mul_right(q, qmax, d, (%Equal.sym(Nat, Nat.mul(qmax, d), total, e) : N.lt(p, _); N.lt_of_le_of_lt(p, U32.to_nat(a), total, lower, limit)))

def sum_safe(+b: U32, +limit: Nat, +bound: U32, e: {Nat.add(U32.to_nat(b), limit) == U32.to_nat(bound) : Nat}) ->
    N.lt(Nat.add(U32.to_nat(b), limit), L.pow2(32n)):
  %Equal.sym(Nat, Nat.add(U32.to_nat(b), limit), U32.to_nat(bound), e) : N.lt(_, L.pow2(32n))
  L.u32_to_nat_lt(bound)

def scalar(+base: U32, +x: U32, +qmax: Nat, +bound: U32, +exact: {Nat.add(U32.to_nat(base), qmax) == U32.to_nat(bound) : Nat},
    lo: {U32.is_lt(base, 4135) == False{} : Bool}, hi: {U32.is_lt(bound, 6918) == True{} : Bool}, small: N.lt(U32.to_nat(x), qmax),
    outside: N.le(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n))) -> {U.decomp(U32.add(base, x)) == F.one(U32.add(base, x)) : String}:
  +b = U32.to_nat(base)
  +r = U32.to_nat(x)
  +s = Nat.add(b, r)
  +e = Nat.add(b, qmax)
  +hi0 = N.add_lt_add_left(r, qmax, b, small)
  +room = N.lt_trans(s, e, L.pow2(32n), hi0, sum_safe(base, qmax, bound, exact))
  +c = U32.add(base, x)
  +add = Equal.sym(Nat, U32.to_nat(c), s, L.u32_add_nat(base, x, room))
  J.scalar(c,
    (%add : N.le(U32.to_nat(4135), _); N.le_trans(U32.to_nat(4135), b, s, J.lower(base, 4135, lo), N.le_add_right(b, r))),
    (%add : N.lt(_, U32.to_nat(6918));
      N.lt_trans(s, e, U32.to_nat(6918), hi0, (%Equal.sym(Nat, e, U32.to_nat(bound), exact) : N.lt(_, U32.to_nat(6918)); J.lt(bound, 6918, hi)))), outside)

def trail(empty: Bool, +t: U32, point: {U.decomp(U32.add(4519, t)) == F.one(U32.add(4519, t)) : String}) ->
    F.fixed(Bool.pick(String, empty, SNil{}, F.one(U32.add(4519, t)))):
  match empty:
    case True{}: Unit{}
    case False{}: (point, Unit{})

def fixed(+s: U32, +room: N.lt(U32.to_nat(s), U32.to_nat(11172)), +outside: N.le(Nat.add(U32.to_nat(44032), U32.to_nat(11172)), L.pow2(32n))) -> F.fixed(U.hangul.dec(s)):
  +q = U32.div(s, 588)
  +r = U32.mod(s, 588)
  +v = U32.div(r, 28)
  +t = U32.mod(s, 28)
  first : N.lt(U32.to_nat(q), 19n) = div_bound(s, 588, 19n, U32.to_nat(11172), Count.exact(), room, L.u32_divmod_nat(s, 588, {==}))
  second : N.lt(U32.to_nat(v), 21n) = div_bound(r, 28, 21n, U32.to_nat(588), {==}, mod_bound(s, 588, L.u32_divmod_nat(s, 588, {==})), L.u32_divmod_nat(r, 28, {==}))
  third : N.lt(U32.to_nat(t), 28n) = mod_bound(s, 28, L.u32_divmod_nat(s, 28, {==}))
  (scalar(4352, q, 19n, 4371, C.add(4352, 19, 4371, {==}, {==}), {==}, {==}, first, outside),
    scalar(4449, v, 21n, 4470, C.add(4449, 21, 4470, {==}, {==}), {==}, {==}, second, outside),
    trail(U32.is_eq(t, 0), t, scalar(4519, t, 28n, 4547, C.add(4519, 28, 4547, {==}, {==}), {==}, {==}, third, outside)))
