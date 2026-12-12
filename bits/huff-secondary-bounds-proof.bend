import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-assignment-bounds-proof.bend as Bounds
import ./huff-index-digits-proof.bend as Digit
import ./huff-long-index-proof.bend as Long
import ./huff-protected-root-fold-proof.bend as Word
import ./huff-reverse-geometry-proof.bend as Reverse
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as Stride
import ./huff-visited-prefix-proof.bend as V

def Local(+n: Nat, +i: Nat, +s: Nat, +d: Nat) -> Type:
  N.lt(Stride.last(n, i, s), L.pow2(d)) & N.le(s, L.pow2(d))

def msb(n: Nat, +i: Nat, +d: Nat, nonzero: N.lt(0n, n), full: N.le(Nat.add(i, n), L.pow2(d))) -> Local(n, i, 1n, d):
  match n:
    case 0n: Empty.absurd(Local(0n, i, 1n, d), N.lt_zero(0n)(nonzero))
    case 1n+ +p: (Bounds.last_msb(p, i, L.pow2(d), full), N.succ_le_of_lt(0n, L.pow2(d), F.pow2_pos(d)))

def lsb(n: Nat, +i: Nat, +s: Nat, +d: Nat, nonzero: N.lt(0n, n), +full: {Nat.mul(n, s) == L.pow2(d) : Nat}, start: N.lt(i, s)) -> Local(n, i, s, d):
  match n:
    case 0n: Empty.absurd(Local(0n, i, s, d), N.lt_zero(0n)(nonzero))
    case 1n+ +p:
      +whole = L.pow2(d)
      step : N.le(s, whole) = (%full : N.le(s, _); N.le_add_right(s, Nat.mul(p, s)))
      (Bounds.last_lsb(p, i, s, whole, full, start), step)

def digit_bounds(order: Bool, +root: U32, +len: U32, +max: U32, +code: U32,
    +root_le: N.le(U32.to_nat(root), U32.to_nat(len)), +fit_len: N.lt(U32.to_nat(len), 32n),
    +fit_d: N.lt(U32.to_nat(U32.sub(max, root)), 32n), +fit_t: N.lt(U32.to_nat(U32.sub(len, root)), 32n),
    +width: {Nat.add(U32.to_nat(U32.sub(len, root)), U32.to_nat(U32.sub(max, len))) == U32.to_nat(U32.sub(max, root)) : Nat},
    +count: {A.repetitions(max, len) == L.pow2(U32.to_nat(U32.sub(max, len))) : Nat}) ->
    Local(A.repetitions(max, len), U32.to_nat(Long.local_start(order, root, len, max, code)), U32.to_nat(A.step_size(order, U32.sub(len, root))), U32.to_nat(U32.sub(max, root))):
  match order:
    case True{}:
      +g = U32.to_nat(U32.sub(max, len))
      +t = U32.to_nat(U32.sub(len, root))
      +d = U32.to_nat(U32.sub(max, root))
      +n = A.repetitions(max, len)
      positive : N.lt(0n, n) = (%Equal.sym(Nat, n, L.pow2(g), count) : N.lt(0n, _); F.pow2_pos(g))
      +part = Digit.low(code, U32.sub(len, root))
      +p = U32.to_nat(part)
      +i = Long.local_start(True{}, root, len, max, code)
      +small = F.mask_lt(code, U32.sub(len, root))
      +shift : {U32.to_nat(i) == Nat.mul(p, L.pow2(g)) : Nat} = F.shln_nat(part, g, V.shl_fit(t, g, d, p, width, fit_d, small))
      full : N.le(Nat.add(U32.to_nat(i), n), L.pow2(d)) = (
        %Equal.sym(Nat, U32.to_nat(i), Nat.mul(p, L.pow2(g)), shift) : N.le(Nat.add(_, n), L.pow2(d))
        %Equal.sym(Nat, n, L.pow2(g), count) : N.le(Nat.add(Nat.mul(p, L.pow2(g)), _), L.pow2(d))
        Bounds.upper_msb(p, t, g, d, width, small))
      msb(n, U32.to_nat(i), d, positive, full)
    case False{}:
      +g = U32.to_nat(U32.sub(max, len))
      +t = U32.to_nat(U32.sub(len, root))
      +d = U32.to_nat(U32.sub(max, root))
      +n = A.repetitions(max, len)
      positive : N.lt(0n, n) = (%Equal.sym(Nat, n, L.pow2(g), count) : N.lt(0n, _); F.pow2_pos(g))
      +wire = Short.wire(False{}, len, code)
      +i = Long.local_start(False{}, root, len, max, code)
      +step = U32.to_nat(A.step_size(False{}, U32.sub(len, root)))
      +step_eq = F.shln_one_nat(t, fit_t)
      full : {Nat.mul(n, step) == L.pow2(d) : Nat} = (
        %Equal.sym(Nat, n, L.pow2(g), count) : {Nat.mul(_, step) == L.pow2(d) : Nat}
        %Equal.sym(Nat, step, L.pow2(t), step_eq) : {Nat.mul(L.pow2(g), _) == L.pow2(d) : Nat}
        Bounds.upper_lsb(t, g, d, width))
      small : N.lt(U32.to_nat(i), step) = (
        %Equal.sym(Nat, step, L.pow2(t), step_eq) : N.lt(U32.to_nat(i), _)
        Digit.high_fits(wire, root, len, root_le, Reverse.reversed_fits(U32.to_nat(len), code, N.le_of_lt(U32.to_nat(len), 32n, fit_len))))
      lsb(n, U32.to_nat(i), step, d, positive, full, small)

def local(order: Bool, +root: U32, +len: U32, +max: U32, +code: U32,
    +root_le: N.le(U32.to_nat(root), U32.to_nat(len)), +len_le: N.le(U32.to_nat(len), U32.to_nat(max)), +max_fit: N.lt(U32.to_nat(max), 32n)) ->
    Local(A.repetitions(max, len), U32.to_nat(Long.local_start(order, root, len, max, code)), U32.to_nat(A.step_size(order, U32.sub(len, root))), U32.to_nat(U32.sub(max, root))):
  +g = U32.to_nat(U32.sub(max, len))
  +t = U32.to_nat(U32.sub(len, root))
  +d = U32.to_nat(U32.sub(max, root))
  +fit_d = Word.gap_fit(max, root, N.le_trans(U32.to_nat(root), U32.to_nat(len), U32.to_nat(max), root_le, len_le), max_fit)
  +fit_g = Word.gap_fit(max, len, len_le, max_fit)
  +fit_len = N.lt_of_le_of_lt(U32.to_nat(len), U32.to_nat(max), 32n, len_le, max_fit)
  +fit_t = Word.gap_fit(len, root, root_le, fit_len)
  +width = Equal.trans(Nat, Nat.add(t, g), Nat.add(g, t), d, N.add_comm(t, g), Long.widths(root, len, max, root_le, len_le))
  digit_bounds(order, root, len, max, code, root_le, fit_len, fit_d, fit_t, width, F.shln_one_nat(g, fit_g))
