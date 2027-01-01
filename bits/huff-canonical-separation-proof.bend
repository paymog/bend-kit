import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./huff-bands-proof.bend as Bands
import ./huff-count-nat-proof.bend as Count
import ./huff-canonical-entry-proof.bend as Entry
import ./huff-plan-membership-proof.bend as Member
import ./huff-prefix-interval-proof.bend as Range

def strict(+a: Nat, +b: Nat, +r: Nat, +s: Nat, +base: Nat,
    h: N.lt(r, s), ax: {a == Nat.add(base, r) : Nat}, ay: {b == Nat.add(base, s) : Nat}) -> N.lt(a, b):
  %Equal.sym(Nat, a, Nat.add(base, r), ax) : N.lt(_, b)
  %Equal.sym(Nat, b, Nat.add(base, s), ay) : N.lt(Nat.add(base, r), _)
  N.add_lt_add_left(r, s, base, h)

def same_len(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +sym: U32, +l: U32, +a: U32, +b: U32,
    +wide: U32, +window: Nat, earlier: N.lt(i, j), member: Member.At(~B.Encoding, es, i, B.Encoding{sym, l, a}),
    ex: Entry.Entry<xs, l, a, Member.count_before(es, i, l)>, ey: Entry.Entry<xs, l, b, Member.count_before(es, j, l)>,
    x: Range.Range(U32.to_nat(U32.sub(wide, l)), U32.to_nat(a), window), y: Range.Range(U32.to_nat(U32.sub(wide, l)), U32.to_nat(b), window)) -> Empty:
  Entry.Canonical{ax0, ax1, ax2, ax3, ax4, ax5} = ex
  Entry.Canonical{ay0, ay1, ay2, ay3, ay4, ay5} = ey
  +base = Bands.start(~List<&2, B.Code>, ~Count.nat_tally, U32.to_nat(l), xs)
  +r = Member.count_before(es, i, l)
  +s = Member.count_before(es, j, l)
  Range.same(U32.to_nat(U32.sub(wide, l)), U32.to_nat(a), U32.to_nat(b), window,
    strict(U32.to_nat(a), U32.to_nat(b), r, s, base, Member.earlier(es, i, j, sym, l, a, earlier, member), ax4, ay4), x, y)

def mixed(+xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +l: U32, +m: U32, +a: U32, +b: U32,
    +wide: U32, +window: Nat, order: N.lt(U32.to_nat(l), U32.to_nat(m)), fit: N.le(U32.to_nat(m), U32.to_nat(wide)),
    ex: Entry.Entry<xs, l, a, Member.count_before(es, i, l)>, ey: Entry.Entry<xs, m, b, Member.count_before(es, j, m)>,
    x: Range.Range(U32.to_nat(U32.sub(wide, l)), U32.to_nat(a), window), y: Range.Range(U32.to_nat(U32.sub(wide, m)), U32.to_nat(b), window)) -> Empty:
  Entry.Canonical{ax0, ax1, ax2, ax3, ax4, ax5} = ex
  Entry.Canonical{ay0, ay1, ay2, ay3, ay4, ay5} = ey
  Range.mixed(~List<&2, B.Code>, ~Count.nat_tally, xs, l, m, wide, U32.to_nat(a), U32.to_nat(b), Member.count_before(es, i, l),
    Member.count_before(es, j, m), window, order, fit, ax3, ax4, ay4, x, y)

def order(first: Bool, second: Bool, +xs: List<&2, B.Code>, +es: List<&2, B.Encoding>, +i: Nat, +j: Nat, +sym: U32, +l: U32, +m: U32,
    +a: U32, +b: U32, +wide: U32, +window: Nat, lm: {Nat.is_lt(U32.to_nat(l), U32.to_nat(m)) == first : Bool}, ml: {Nat.is_lt(U32.to_nat(m), U32.to_nat(l)) == second : Bool},
    +fits_l: N.le(U32.to_nat(l), U32.to_nat(wide)), +fits_m: N.le(U32.to_nat(m), U32.to_nat(wide)),
    earlier: N.lt(i, j), member: Member.At(~B.Encoding, es, i, B.Encoding{sym, l, a}),
    ex: Entry.Entry<xs, l, a, Member.count_before(es, i, l)>, ey: Entry.Entry<xs, m, b, Member.count_before(es, j, m)>,
    x: Range.Range(U32.to_nat(U32.sub(wide, l)), U32.to_nat(a), window), y: Range.Range(U32.to_nat(U32.sub(wide, m)), U32.to_nat(b), window)) -> Empty:
  match first second:
    case True{} _: mixed(xs, es, i, j, l, m, a, b, wide, window, lm, fits_m, ex, ey, x, y)
    case False{} True{}: mixed(xs, es, j, i, m, l, b, a, wide, window, ml, fits_l, ey, ex, y, x)
    case False{} False{}:
      +a0 = U32.to_nat(l)
      +b0 = U32.to_nat(m)
      +e = L.u32_to_nat_inj(l, m, N.le_antisymm(a0, b0, N.le_of_not_lt(b0, a0, ml), N.le_of_not_lt(a0, b0, lm)))
      shared : Entry.Entry<xs, l, b, Member.count_before(es, j, l)> = (%Equal.sym(U32, l, m, e) : Entry.Entry<xs, _, b, Member.count_before(es, j, _)>; ey)
      common : Range.Range(U32.to_nat(U32.sub(wide, l)), U32.to_nat(b), window) = (%Equal.sym(U32, l, m, e) : Range.Range(U32.to_nat(U32.sub(wide, _)), U32.to_nat(b), window); y)
      same_len(xs, es, i, j, sym, l, a, b, wide, window, earlier, member, ex, shared, x, common)
