import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-canonical-separation-proof.bend as Separation
import ./huff-index-digits-proof.bend as D
import ./huff-plan-membership-proof.bend as Member
import ./huff-prefix-interval-proof.bend as Range
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-reverse-geometry-proof.bend as Geometry
import ./huff-reverse-prefix-proof.bend as Rev
import ./huff-short-index-proof.bend as Short
import ./huff-visited-prefix-proof.bend as V

def normal(msb: Bool, +w: U32, +len: U32, +max: U32, +code: U32,
    +ok: N.le(U32.to_nat(len), U32.to_nat(max)), +max_ok: N.le(U32.to_nat(max), 32n),
    fits: N.lt(U32.to_nat(code), L.pow2(U32.to_nat(len))), read: {B.field(msb, len, w) == Short.wire(msb, len, code) : U32}) ->
    {D.high(V.normalized(msb, max, B.field(msb, max, w)), U32.sub(max, len)) == code : U32}:
  match msb:
    case True{}:
      Equal.trans(U32, D.high(B.field(True{}, max, w), U32.sub(max, len)), B.field(True{}, len, w), code, D.high_prefix(w, len, max, ok, max_ok), read)
    case False{}:
      +l = U32.to_nat(len)
      +m = U32.to_nat(max)
      +g = U32.to_nat(U32.sub(max, len))
      +v = B.field(False{}, max, w)
      +actual = B.field(False{}, len, w)
      +wire = Short.wire(False{}, len, code)
      +width = Prefix.split_width(len, max, ok)
      +len_ok = N.le_trans(l, m, 32n, ok, max_ok)
      +sum_ok : N.le(Nat.add(l, g), 32n) = (%Equal.sym(Nat, Nat.add(l, g), m, width) : N.le(_, 32n); max_ok)
      first : {U32.shrn(B.rev(m, v, 0), g) == B.rev(l, v, 0) : U32} =
        (%width : {U32.shrn(B.rev(_, v, 0), g) == B.rev(l, v, 0) : U32}; Rev.high_rev(v, l, g, sum_ok))
      second : {B.rev(l, v, 0) == B.rev(l, actual, 0) : U32} =
        Equal.trans(U32, B.rev(l, v, 0), B.rev(l, D.low(v, len), 0), B.rev(l, actual, 0),
          Equal.sym(U32, B.rev(l, D.low(v, len), 0), B.rev(l, v, 0), Rev.low_rev(v, len, len_ok)),
          Equal.cong(U32, U32, x => B.rev(l, x, 0), D.low(v, len), actual, D.low_prefix(w, len, max, ok)))
      Equal.trans(U32, U32.shrn(B.rev(m, v, 0), g), B.rev(l, actual, 0), code,
        Equal.trans(U32, U32.shrn(B.rev(m, v, 0), g), B.rev(l, v, 0), B.rev(l, actual, 0), first, second),
        Equal.trans(U32, B.rev(l, actual, 0), B.rev(l, wire, 0), code,
          Equal.cong(U32, U32, x => B.rev(l, x, 0), actual, wire, read), Geometry.involution(len, code, len_ok, fits)))

def separate(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +sym: U32, +l: U32, +m: U32, +a: U32, +b: U32,
    +msb: Bool, +w: U32, +max_ok: N.le(U32.to_nat(B.lens.max(xs, 0)), 32n), earlier: N.lt(i, j), member: Member.At(~B.Encoding, es, i, B.Encoding{sym, l, a}),
    +first: Entry.Entry<xs, l, a, Member.count_before(es, i, l)>, +second: Entry.Entry<xs, m, b, Member.count_before(es, j, m)>,
    x: {B.field(msb, l, w) == Short.wire(msb, l, a) : U32}, y: {B.field(msb, m, w) == Short.wire(msb, m, b) : U32}) -> Empty:
  Entry.Canonical{ax0, +fits_l, ax2, ax3, ax4, ax5} = first
  Entry.Canonical{ay0, +fits_m, ay2, ay3, ay4, ay5} = second
  +max = B.lens.max(xs, 0)
  +v = V.normalized(msb, max, B.field(msb, max, w))
  Separation.order(Nat.is_lt(U32.to_nat(l), U32.to_nat(m)), Nat.is_lt(U32.to_nat(m), U32.to_nat(l)), xs, es, i, j, sym, l, m, a, b, max, U32.to_nat(v),
    {==}, {==}, fits_l, fits_m, earlier, member, first, second,
    Range.at(v, U32.sub(max, l), a, normal(msb, w, l, max, a, fits_l, max_ok, ax5, x)),
    Range.at(v, U32.sub(max, m), b, normal(msb, w, m, max, b, fits_m, max_ok, ay5, y)))
