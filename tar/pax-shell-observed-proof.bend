import Base
import ./archive-grow-proof.bend as G
import ./header-archive-read-proof.bend as Header
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ./pax-decimal-space-proof.bend as Space
import ./pax-key-proof.bend as Key
import ./pax-parser-geometry-proof.bend as Fit
import ./pax-record-write-proof.bend as Record
import ./pax-shell-canonical-proof.bend as Canon
import ./pax-shell-proof.bend as Shell
import ./window-relocate-proof.bend as Move
import ../bits/array-proof.bend as Shape
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as Local
import ../bytes/reverse-proof.bend as R
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def index(+i: U32, +hi: U32, fit: N.le(U32.to_nat(i), U32.to_nat(hi))) -> {Packed.advance(U32.to_nat(i), 0) == i : U32}:
  +j = U32.to_nat(i)
  +p = Packed.advance(j, 0)
  L.u32_to_nat_inj(p, i, Equal.trans(Nat, U32.to_nat(p), Nat.add(j, U32.to_nat(0)), j,
    Fit.advance_inside(j, 0, hi, (%Equal.sym(Nat, Nat.add(j, 0n), j, N.add_zero(j)) : N.le(_, U32.to_nat(hi)); fit)), N.add_zero(j)))

def fields(+v: U32, +d: U32, +t: Tree.Tree<U32>, +at: {Packed.advance(U32.to_nat(d), 0) == d : U32},
    digits: H.ReadSpan(Dec.digits(U32.to_nat(d), v, Nil{}), t, 0),
    key: H.ReadSpan(32 <> Key.chars("path="), t, d)) ->
    H.ReadSpan(Dec.digits(U32.to_nat(d), v, 32 <> Nil{}), t, 0) &
    H.ReadSpan(Key.chars("path="), t, Packed.advance(1n+U32.to_nat(d), 0)):
  (space, path) = key
  +f = U32.to_nat(d)
  +k = H.span.len(Dec.digits(f, v, Nil{}))
  (Space.spaced(f, v, t, 0, digits,
    (%Equal.sym(Nat, k, f, Shell.digits_len(d, v)) : H.ReadSpan(32 <> Nil{}, t, Packed.advance(_, 0));
     %Equal.sym(U32, Packed.advance(f, 0), d, at) : H.ReadSpan(32 <> Nil{}, t, _);
     (space, Unit{}))),
   (%Equal.sym(U32, Packed.advance(1n+f, 0), U32.add(Packed.advance(f, 0), 1), Move.advance_next(f, 0)) : H.ReadSpan(Key.chars("path="), t, _);
    %Equal.sym(U32, Packed.advance(f, 0), d, at) : H.ReadSpan(Key.chars("path="), t, U32.add(_, 1)); path))

def read(+v: U32, +d: U32, +lim: Nat, +room: N.lt(Nat.add(U32.to_nat(v), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    +before_line: N.le(Nat.add(6n, U32.to_nat(d)), U32.to_nat(U32.sub(v, 1))),
    +line: N.lt(U32.to_nat(U32.sub(v, 1)), U32.to_nat(v)), +fit: N.le(U32.to_nat(d), U32.to_nat(v))) ->
    H.ReadSpan(Dec.digits(U32.to_nat(d), v, 32 <> Nil{}), Record.shell(v, d), 0) &
    H.ReadSpan(Key.chars("path="), Record.shell(v, d), Packed.advance(1n+U32.to_nat(d), 0)):
  +dp = Local.depth(Local.words(v))
  +a = Packed.alloc(v)
  +pre = Record.prefix(v, d)
  +f = U32.to_nat(d)
  +end = U32.to_nat(U32.sub(v, 1))
  +size = U32.to_nat(v)
  +cap = Nat.mul(L.pow2(dp), 4n)
  +small = R.depth_of(v, lim, room, hu)
  +hd = N.lt_trans(dp, 31n, 32n, small, {==})
  +bytes = Header.byte_cap(dp, small)
  +b = R.cap_of(v, lim, room, hu)
  +room_end = N.lt_of_lt_of_le(end, size, cap, line, b)
  +room_key = N.lt_of_le_of_lt(Nat.add(6n, f), end, cap, before_line, room_end)
  +left = N.le_trans(f, Nat.add(6n, f), end, N.le_add_left(f, 6n), before_line)
  +room_f : N.lt(Nat.add(0n, Nat.add(f, 0n)), cap) =
    (%Equal.sym(Nat, Nat.add(f, 0n), f, N.add_zero(f)) : N.lt(_, cap); N.lt_of_le_of_lt(f, end, cap, left, room_end))
  +at = index(d, v, fit)
  fields(v, d, Record.shell(v, d), at,
    Shell.digits(v, d, dp, cap, hd, N.le_refl(cap), bytes, room_key, room_end, left,
      Shape.shape_copy(dp, Packed.as_bits(pre), G.shape(v, pre, Canon.prefix(v, d, lim, room, hu, fit))),
      Shell.prefix_span(v, d, f, a, dp, cap, {==}, at, Shape.shape_copy(dp, Packed.as_bits(a), Packed.fresh_shape(dp)), hd, N.le_refl(cap), bytes, room_f)),
    Shell.key(v, d, dp, cap, hd, N.le_refl(cap), bytes, room_key, room_end, before_line,
      Shape.shape_copy(dp, Packed.as_bits(pre), G.shape(v, pre, Canon.prefix(v, d, lim, room, hu, fit)))))
