import Base
import ./netip.bend as Netip
import ./show-v4-proof.bend as V4
import ./show-mapped-proof.bend as Mapped
import ./show-octet-proof.bend as Num
import ./show-decimal-proof.bend as Decimal
import ./v6-roundtrip-proof.bend as V6
import ./v6-run-proof.bend as BoolProof

def mapped(+a: U32, +b: U32, +c: U32) -> Bool:
  Bool.and(U32.is_zero(a), Bool.and(U32.is_zero(b), U32.is_eq(c, 65535)))

def rfc5952.case(m: Bool, a: U32, b: U32, c: U32, d: U32) -> String:
  match m:
    case True{}:
      Mapped.text(d)
    case False{}:
      V6.spec(a, b, c, d)

def rfc5952(+a: U32, +b: U32, +c: U32, +d: U32) -> String:
  rfc5952.case(mapped(a, b, c), a, b, c, d)

def canonical.case(m: Bool, +a: U32, +b: U32, +c: U32, +d: U32) ->
  {Netip.v6.show.mapped(m, a, b, c, d) == rfc5952.case(m, a, b, c, d) : String}:
  match m:
    case True{}:
      {==}
    case False{}:
      V6.show(a, b, c, d)

def canonical(+a: U32, +b: U32, +c: U32, +d: U32) -> {Netip.show(Netip.V6{a, b, c, d}) == rfc5952(a, b, c, d) : String}:
  canonical.case(mapped(a, b, c), a, b, c, d)

def mapped.parts(+a: U32, +b: U32, +c: U32, +d: U32, za: {a == 0 : U32}, zb: {b == 0 : U32}, hi: {c == 65535 : U32}) ->
  V6.AddressText(Netip.V6{a, b, c, d}, Mapped.text(d)):
  %Equal.sym(U32, a, 0, za) : V6.AddressText(Netip.V6{_, b, c, d}, Mapped.text(d))
  %Equal.sym(U32, b, 0, zb) : V6.AddressText(Netip.V6{0, _, c, d}, Mapped.text(d))
  %Equal.sym(U32, c, 65535, hi) : V6.AddressText(Netip.V6{0, 0, _, d}, Mapped.text(d))
  (Mapped.parse(d), Mapped.clean(d))

def mapped.decode(+a: U32, +b: U32, +c: U32, +d: U32, +h: {mapped(a, b, c) == True{} : Bool}) ->
  V6.AddressText(Netip.V6{a, b, c, d}, Mapped.text(d)):
  +x = U32.is_zero(a)
  +y = U32.is_zero(b)
  +z = U32.is_eq(c, 65535)
  +rest = BoolProof.and.right(x, Bool.and(y, z), h)
  mapped.parts(a, b, c, d, Decimal.zero.eq(a, BoolProof.and.left(x, Bool.and(y, z), h)),
    Decimal.zero.eq(b, BoolProof.and.left(y, z, rest)), Num.eq.of.word(c, 65535, BoolProof.and.right(y, z, rest)))

def v6.case(m: Bool, +a: U32, +b: U32, +c: U32, +d: U32, hm: {mapped(a, b, c) == m : Bool}) ->
  V6.AddressText(Netip.V6{a, b, c, d}, Netip.v6.show.mapped(m, a, b, c, d)):
  match m:
    case True{}:
      mapped.decode(a, b, c, d, hm)
    case False{}:
      %Equal.sym(String, Netip.v6.show.mapped(False{}, a, b, c, d), V6.spec(a, b, c, d), V6.show(a, b, c, d)) :
        V6.AddressText(Netip.V6{a, b, c, d}, _)
      V6.decode(a, b, c, d)

def address(+a: Netip.Addr) -> V6.AddressText(a, Netip.show(a)):
  match a:
    case Netip.V4{+w}:
      (V4.parse(w), V4.slash(w))
    case Netip.V6{+a, +b, +c, +d}:
      v6.case(mapped(a, b, c), a, b, c, d, {==})

def address.read(+a: Netip.Addr, q: V6.AddressText(a, Netip.show(a))) -> {Netip.parse(Netip.show(a)) == Some{a} : Maybe<&2, Netip.Addr>}:
  (rd, clean) = q
  rd

def parse(+a: Netip.Addr) -> {Netip.parse(Netip.show(a)) == Some{a} : Maybe<&2, Netip.Addr>}:
  address.read(a, address(a))
