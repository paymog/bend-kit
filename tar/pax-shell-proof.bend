import Base
import ./header-frame-proof.bend as F
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ./pax-record-write-proof.bend as R
import ./span-before-byte-proof.bend as Before
import ../bytes/append-proof.bend as Packed
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def shell_shape(+len: U32, +d: U32, +dp: Nat,
    digits: Shape.shape(dp, Packed.as_bits(R.prefix(len, d)))) -> Shape.shape(dp, Packed.as_bits(R.shell(len, d))):
  F.put.shape(dp, R.text(len, d), U32.sub(len, 1), 10, F.text.shape(" path=", dp, R.prefix(len, d), d, digits))

def empty_tail(+v: U32, +f: Nat, +a: Tree.Tree<U32>, +dp: Nat, +lim: Nat,
    sh: Shape.shape(dp, Packed.as_bits(a)) & Shape.shape(dp, Packed.as_bits(a)),
    hd: N.lt(dp, 32n), hl: N.le(lim, Nat.mul(L.pow2(dp), 4n)), hu: N.le(lim, L.pow2(32n)), end: N.lt(Nat.add(0n, Nat.add(f, 0n)), lim)) ->
    H.ReadSpan(Dec.digits(f, v, Nil{}), Dec.put(f, a, U32.sub(Packed.advance(f, 0), 1), v), 0):
  Dec.put.span(f, Nil{}, a, 0, v, dp, lim, sh, hd, hl, hu, end, Unit{})

def prefix_span(+len: U32, +d: U32, +f: Nat, +a: Tree.Tree<U32>, +dp: Nat, +lim: Nat, fuel: {f == U32.to_nat(d) : Nat}, advance: {Packed.advance(f, 0) == d : U32},
    sh: Shape.shape(dp, Packed.as_bits(a)) & Shape.shape(dp, Packed.as_bits(a)),
    hd: N.lt(dp, 32n), hl: N.le(lim, Nat.mul(L.pow2(dp), 4n)), hu: N.le(lim, L.pow2(32n)), end: N.lt(Nat.add(0n, Nat.add(f, 0n)), lim)) ->
    H.ReadSpan(Dec.digits(U32.to_nat(d), len, Nil{}), Dec.put(U32.to_nat(d), a, U32.sub(d, 1), len), 0):
  %fuel : H.ReadSpan(Dec.digits(_, len, Nil{}), Dec.put(_, a, U32.sub(d, 1), len), 0)
  %advance : H.ReadSpan(Dec.digits(f, len, Nil{}), Dec.put(f, a, U32.sub(_, 1), len), 0)
  empty_tail(len, f, a, dp, lim, sh, hd, hl, hu, end)

def digits_len(+d: U32, +len: U32) -> {H.span.len(Dec.digits(U32.to_nat(d), len, Nil{})) == U32.to_nat(d) : Nat}:
  Equal.trans(Nat, H.span.len(Dec.digits(U32.to_nat(d), len, Nil{})), Nat.add(U32.to_nat(d), 0n), U32.to_nat(d),
    Dec.digits.length(U32.to_nat(d), len, Nil{}), N.add_zero(U32.to_nat(d)))

def digits_before(+d: U32, +len: U32, +limit: Nat, h: N.le(U32.to_nat(d), limit)) ->
    N.le(Nat.add(H.span.len(Dec.digits(U32.to_nat(d), len, Nil{})), 0n), limit):
  %Equal.sym(Nat, H.span.len(Dec.digits(U32.to_nat(d), len, Nil{})), U32.to_nat(d), digits_len(d, len)) : N.le(Nat.add(_, 0n), limit)
  %Equal.sym(Nat, Nat.add(U32.to_nat(d), 0n), U32.to_nat(d), N.add_zero(U32.to_nat(d))) : N.le(_, limit)
  h

def digits(+len: U32, +d: U32, +dp: Nat, +lim: Nat, +hd: N.lt(dp, 32n), +hl: N.le(lim, Nat.mul(L.pow2(dp), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +key_end: N.lt(Nat.add(6n, U32.to_nat(d)), lim), +line_end: N.lt(U32.to_nat(U32.sub(len, 1)), lim),
    +left: N.le(U32.to_nat(d), U32.to_nat(U32.sub(len, 1))),
    shapes: Shape.shape(dp, Packed.as_bits(R.prefix(len, d))) & Shape.shape(dp, Packed.as_bits(R.prefix(len, d))),
    prefix: H.ReadSpan(Dec.digits(U32.to_nat(d), len, Nil{}), R.prefix(len, d), 0)) ->
    H.ReadSpan(Dec.digits(U32.to_nat(d), len, Nil{}), R.shell(len, d), 0):
  (a, b) = shapes
  +p = R.prefix(len, d)
  +s = R.text(len, d)
  +ds = Dec.digits(U32.to_nat(d), len, Nil{})
  before = F.span.before.text(ds, " path=", p, dp, lim, 0, d, Shape.shape_copy(dp, Packed.as_bits(p), a),
    hd, hl, hu, digits_before(d, len, U32.to_nat(d), N.le_refl(U32.to_nat(d))), key_end, prefix)
  Before.span(ds, s, dp, lim, 0, U32.sub(len, 1), 10, Shape.shape_copy(dp, Packed.as_bits(s), F.text.shape(" path=", dp, p, d, b)), hd, hl, hu,
    digits_before(d, len, U32.to_nat(U32.sub(len, 1)), left), line_end, before)

def key(+len: U32, +d: U32, +dp: Nat, +lim: Nat,
    +hd: N.lt(dp, 32n), +hl: N.le(lim, Nat.mul(L.pow2(dp), 4n)), +hu: N.le(lim, L.pow2(32n)),
    +key_end: N.lt(Nat.add(6n, U32.to_nat(d)), lim), +line_end: N.lt(U32.to_nat(U32.sub(len, 1)), lim),
    +left: N.le(Nat.add(6n, U32.to_nat(d)), U32.to_nat(U32.sub(len, 1))),
    shapes: Shape.shape(dp, Packed.as_bits(R.prefix(len, d))) & Shape.shape(dp, Packed.as_bits(R.prefix(len, d)))) ->
    H.ReadSpan(F.text.bytes(" path="), R.shell(len, d), d):
  (a, b) = shapes
  +p = R.prefix(len, d)
  +s = R.text(len, d)
  raw = F.text.reads(" path=", p, dp, lim, d, Shape.shape_copy(dp, Packed.as_bits(p), a), hd, hl, hu, key_end)
  Before.span(F.text.bytes(" path="), s, dp, lim, d, U32.sub(len, 1), 10, Shape.shape_copy(dp, Packed.as_bits(s), F.text.shape(" path=", dp, p, d, b)), hd, hl, hu, left, line_end, raw)

def newline(+len: U32, +d: U32) -> {Packed.peek(R.shell(len, d), U32.sub(len, 1)) == 10 : U32}:
  Packed.poke_same(R.text(len, d), U32.sub(len, 1), 10)
