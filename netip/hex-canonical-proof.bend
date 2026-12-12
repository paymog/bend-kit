import Base
import ./netip.bend as Netip
import ./show-hex-proof.bend as H
import ../bits/field-proof.bend as F
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Lower(text: String) -> Data:
  match text:
    case SNil{}:
      Unit
    case SCon{Chr{+c}, t}:
      +Sigma<{H.lower.ascii(c) == True{} : Bool}, _ => Lower(t)>

def lower.cons(+d: U32, +s: String, g: H.Glyph(d), h: Lower(s)) -> Lower(H.cons(d, s)):
  (rd, dot, slash, colon, lower) = g
  (lower, h)

def lower.fixed(+f: Nat, +n: U32, +s: String, h: Lower(s)) -> Lower(H.fixed(n, f, s)):
  match f:
    case 0n:
      h
    case 1n+ +p:
      +d = U32.and(n, 15)
      lower.fixed(p, U32.shrn(n, 4n), H.cons(d, s), lower.cons(d, s, H.glyph(d, F.mask_lt(n, 4)), h))

# Allow a single digit even at zero. Every wider representation must reach
# the first value that needs that width.
def Minimum(+n: U32, p: Nat) -> Data:
  match p:
    case 0n:
      Unit
    case 1n+ +k:
      N.le(L.pow2(Nat.mul(1n+k, 4n)), U32.to_nat(n))

def HextetCanonical(+n: U32, +s: String) -> Data:
  +Sigma<Nat, p => +Sigma<{String.length(s) == 1n+p : Nat}, _ =>
    +Sigma<N.le(1n+p, 4n), _ => +Sigma<Minimum(n, p), _ => Lower(s)>>>>

def make(+n: U32, +p: Nat, +s: String, h: N.le(1n+p, 4n), min: Minimum(n, p), e: {H.fixed(n, 1n+p, SNil{}) == s : String}) -> HextetCanonical(n, s):
  +pre = H.fixed(n, 1n+p, SNil{})
  +width : {String.length(pre) == 1n+p : Nat} = (%N.add_zero(p) : {String.length(pre) == 1n+_ : Nat}; H.fixed.len(1n+p, n, SNil{}))
  %e : HextetCanonical(n, _)
  (p, width, h, min, lower.fixed(1n+p, n, SNil{}, Unit{}))

def minimum(+n: U32, +k: U32, +p: Nat, e: {U32.to_nat(k) == L.pow2(Nat.mul(1n+p, 4n)) : Nat}, h: {U32.is_lt(n, k) == False{} : Bool}) -> Minimum(n, 1n+p):
  %e : N.le(_, U32.to_nat(n))
  N.le_of_not_lt(U32.to_nat(n), U32.to_nat(k), (%L.u32_is_lt_nat(n, k) : {_ == False{} : Bool}; h))

def min.bound(+n: U32, +k: U32, +a: Nat, +p: Nat, eq: {a == Nat.mul(1n+p, 4n) : Nat}, e: {U32.to_nat(k) == L.pow2(a) : Nat},
  h: {U32.is_lt(n, k) == False{} : Bool}) -> Minimum(n, 1n+p):
  minimum(n, k, p, Equal.trans(Nat, U32.to_nat(k), L.pow2(a), L.pow2(Nat.mul(1n+p, 4n)), e,
    Equal.cong(Nat, Nat, j => L.pow2(j), a, Nat.mul(1n+p, 4n), eq)), h)

def many(+n: U32, t: Bool, e: {U32.is_lt(n, 4096) == t : Bool}, fit: N.lt(U32.to_nat(n), L.pow2(16n)), lo: {U32.is_lt(n, 256) == False{} : Bool}) ->
  HextetCanonical(n, Netip.hex.many(n, t)):
  match t:
    case False{}:
      make(n, 3n, Netip.hex.four(n), {==}, min.bound(n, 4096, 12n, 2n, {==}, F.shln_one_nat(12n, {==}), e), H.four(n, fit))
    case True{}:
      make(n, 2n, Netip.hex.three(n), {==}, min.bound(n, 256, 8n, 1n, {==}, F.shln_one_nat(8n, {==}), lo), H.three(n, H.below4096(n, e)))

def more(+n: U32, t: Bool, e: {U32.is_lt(n, 256) == t : Bool}, fit: N.lt(U32.to_nat(n), L.pow2(16n)), lo: {U32.is_lt(n, 16) == False{} : Bool}) ->
  HextetCanonical(n, Netip.hex.more(n, t)):
  match t:
    case False{}:
      many(n, U32.is_lt(n, 4096), {==}, fit, e)
    case True{}:
      make(n, 1n, Netip.hex.two(n), {==}, min.bound(n, 16, 4n, 0n, {==}, F.shln_one_nat(4n, {==}), lo), H.two(n, H.below256(n, e)))

def at(+n: U32, t: Bool, e: {U32.is_lt(n, 16) == t : Bool}, fit: N.lt(U32.to_nat(n), L.pow2(16n))) -> HextetCanonical(n, Netip.hex.group.small(n, t)):
  match t:
    case False{}:
      more(n, U32.is_lt(n, 256), {==}, fit, e)
    case True{}:
      make(n, 0n, Netip.hex.char(n), {==}, Unit{}, H.one(n, H.below16(n, e)))

def canonical(+n: U32, fit: N.lt(U32.to_nat(n), L.pow2(16n))) -> HextetCanonical(n, Netip.hex.group(n)):
  at(n, U32.is_lt(n, 16), {==}, fit)
