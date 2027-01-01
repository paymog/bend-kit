import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F
import ./huff-assign-proof.bend as A
import ./huff-index-digits-proof.bend as D
import ./huff-long-index-proof.bend as Long
import ./huff-prefix-width-proof.bend as Prefix
import ./huff-reverse-geometry-proof.bend as Reverse
import ./huff-short-index-proof.bend as Short
import ./huff-stride-proof.bend as S
import ./huff-visited-prefix-proof.bend as V

def digits(+v: U32, +w: U32, +k: U32, hi: {D.high(v, k) == D.high(w, k) : U32}, lo: {D.low(v, k) == D.low(w, k) : U32}) -> {v == w : U32}:
  +d = L.pow2(U32.to_nat(k))
  +b = U32.to_nat(D.high(w, k))
  +x = U32.to_nat(D.low(v, k))
  +y = U32.to_nat(D.low(w, k))
  L.u32_to_nat_inj(v, w,
    (%D.divide(v, k) : {_ == U32.to_nat(w) : Nat}
     %Equal.sym(U32, D.high(v, k), D.high(w, k), hi) : {Nat.add(Nat.mul(U32.to_nat(_), d), x) == U32.to_nat(w) : Nat}
     Equal.trans(Nat, Nat.add(Nat.mul(b, d), x), Nat.add(Nat.mul(b, d), y), U32.to_nat(w),
       Equal.cong(U32, Nat, z => Nat.add(Nat.mul(b, d), U32.to_nat(z)), D.low(v, k), D.low(w, k), lo), D.divide(w, k))))

def msb_local(+root: U32, +len: U32, +max: U32, +code: U32, +off: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)),
    +sub_fit: N.lt(U32.to_nat(U32.sub(max, root)), 32n), +gap_fit: N.lt(U32.to_nat(U32.sub(max, len)), 32n),
    hit: S.Hit<A.repetitions(max, len), U32.to_nat(Long.local_start(True{}, root, len, max, code)), 1n, U32.to_nat(off)>) ->
    {D.high(off, U32.sub(max, len)) == D.low(code, U32.sub(len, root)) : U32}:
  +t = U32.sub(len, root)
  +s = U32.sub(max, root)
  +part = D.low(code, t)
  +same = Long.lsb_widths(root, len, max, a, b)
  +back = Equal.sym(Nat, U32.to_nat(U32.sub(s, t)), U32.to_nat(U32.sub(max, len)), same)
  +eq = Long.tail_fits(root, len, max, a, b)
  %same : {U32.shrn(off, _) == part : U32}
  V.msb(s, t, part, off, eq, sub_fit,
    (%back : N.lt(_, 32n); gap_fit), F.mask_lt(code, t),
    (%back : S.Hit<U32.to_nat(U32.shln(1, _)), U32.to_nat(U32.shln(part, _)), 1n, U32.to_nat(off)>; hit))

def msb_wire(+w: U32, +root: U32, +len: U32, +max: U32, +code: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.le(U32.to_nat(max), 32n),
    +hi: {B.field(True{}, root, w) == B.prefix(True{}, root, len, code) : U32},
    suffix: {D.high(Long.local_offset(True{}, w, root, max), U32.sub(max, len)) == D.low(code, U32.sub(len, root)) : U32}) ->
    {B.field(True{}, len, w) == code : U32}:
  +t = U32.sub(len, root)
  +s = U32.sub(max, root)
  +g = U32.sub(max, len)
  +all = B.field(True{}, max, w)
  +head = B.field(True{}, len, w)
  +i = D.high(all, g)
  +prefix = D.high(head, t)
  +root_field = B.field(True{}, root, w)
  +end = D.low(code, t)
  +head_width = N.le_trans(U32.to_nat(len), U32.to_nat(max), 32n, b, wide)
  high : {prefix == D.high(code, t) : U32} = Equal.trans(U32, prefix, root_field, D.high(code, t), D.high_prefix(w, root, len, a, head_width), hi)
  low : {D.low(head, t) == end : U32} = Equal.trans(U32, D.low(head, t), D.low(i, t), end,
    Equal.cong(U32, U32, x => D.low(x, t), head, i, Equal.sym(U32, i, head, D.high_prefix(w, len, max, b, wide))),
    Equal.trans(U32, D.low(i, t), D.high(Long.local_offset(True{}, w, root, max), g), end, D.slice(all, g, t, s, Long.widths(root, len, max, a, b)), suffix))
  digits(head, code, t, high, low)

def lsb_wire(+w: U32, +root: U32, +len: U32, +max: U32, +code: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)),
    lo: {B.field(False{}, root, w) == B.prefix(False{}, root, len, code) : U32},
    suffix: {D.low(Long.local_offset(False{}, w, root, max), U32.sub(len, root)) == Long.local_start(False{}, root, len, max, code) : U32}) ->
    {B.field(False{}, len, w) == Short.wire(False{}, len, code) : U32}:
  +head = B.field(False{}, len, w)
  +wire = Short.wire(False{}, len, code)
  +all = B.field(False{}, max, w)
  +t = U32.sub(len, root)
  +q = D.high(D.low(all, len), root)
  +r = D.low(Long.local_offset(False{}, w, root, max), t)
  high : {D.high(head, root) == D.high(wire, root) : U32} = Equal.trans(U32, D.high(head, root), q, D.high(wire, root),
    Equal.cong(U32, U32, x => D.high(x, root), head, D.low(all, len), Equal.sym(U32, D.low(all, len), head, D.low_prefix(w, len, max, b))),
    Equal.trans(U32, q, r, D.high(wire, root), Equal.sym(U32, r, q, D.slice(all, root, t, len, Prefix.split_width(root, len, a))), suffix))
  digits(head, wire, root, high,
    Equal.trans(U32, D.low(head, root), B.field(False{}, root, w), D.low(wire, root), D.low_prefix(w, root, len, a), lo))

def read(order: Bool, +w: U32, +root: U32, +len: U32, +max: U32, +code: U32,
    +a: N.le(U32.to_nat(root), U32.to_nat(len)), +b: N.le(U32.to_nat(len), U32.to_nat(max)), +wide: N.lt(U32.to_nat(max), 32n),
    +gap_fit: N.lt(U32.to_nat(U32.sub(max, len)), 32n), +t_fit: N.lt(U32.to_nat(U32.sub(len, root)), 32n), +sub_fit: N.lt(U32.to_nat(U32.sub(max, root)), 32n),
    hi: {B.field(order, root, w) == B.prefix(order, root, len, code) : U32},
    hit: S.Hit<A.repetitions(max, len), U32.to_nat(Long.local_start(order, root, len, max, code)), U32.to_nat(A.step_size(order, U32.sub(len, root))), U32.to_nat(Long.local_offset(order, w, root, max))>) ->
    {B.field(order, len, w) == Short.wire(order, len, code) : U32}:
  match order:
    case True{}:
      msb_wire(w, root, len, max, code, a, b, N.le_of_lt(U32.to_nat(max), 32n, wide), hi,
        msb_local(root, len, max, code, Long.local_offset(True{}, w, root, max), a, b, sub_fit, gap_fit, hit))
    case False{}:
      S.HitAt{+rank, pos, e} = hit
      +t = U32.sub(len, root)
      +wire = Short.wire(False{}, len, code)
      +start = Long.local_start(False{}, root, len, max, code)
      +l = U32.to_nat(len)
      +len_fit = N.le_trans(l, U32.to_nat(max), 32n, b, N.le_of_lt(U32.to_nat(max), 32n, wide))
      lsb_wire(w, root, len, max, code, a, b, hi,
        V.low_eq(Long.local_offset(False{}, w, root, max), t, start, rank, t_fit,
          D.high_fits(wire, root, len, a, Reverse.reversed_fits(l, code, len_fit)), e))
