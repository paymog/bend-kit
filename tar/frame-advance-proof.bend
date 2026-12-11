import Base
import ./archive-terminal-positions-proof.bend as Pos
import ./frame-alignment-proof.bend as Align
import ./frame-geometry-proof.bend as Geo
import ./block-pad-proof.bend as Pad
import ./tar.bend as Tar
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def payload_end(+p: U32, +g: U32, +d: U32, +r: Nat, +lim: U32, +k: Nat,
    +total: {U32.to_nat(g) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))) : Nat},
    +size: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))), +keep: N.le(k, r),
    +room: N.le(Nat.add(U32.to_nat(g), r), U32.to_nat(lim))) -> N.lt(Nat.add(U32.to_nat(d), k), L.pow2(32n)):
  +dn = U32.to_nat(d)
  +pad = U32.to_nat(Tar.pad(d))
  +g_nat = U32.to_nat(g)
  +bound : N.le(pad, g_nat) =
    (%Equal.sym(Nat, g_nat, Nat.add(U32.to_nat(p), pad), total) : N.le(pad, _); N.le_add_left(pad, U32.to_nat(p)))
  Geo.lt_bound(Nat.add(dn, k), lim, N.le_trans(Nat.add(dn, k), Nat.add(g_nat, r), U32.to_nat(lim),
    N.add_le_add(dn, k, g_nat, r, N.le_trans(dn, pad, g_nat, size, bound), keep), room))

def advance(+o: U32, +p: U32, +g: U32, +d: U32, +q: Nat, +k: Nat, +r: Nat, +lim: U32,
    +hp: {U32.to_nat(p) == Nat.add(U32.to_nat(o), 1n+k) : Nat},
    +scale: {L.pow2(9n) == 1n+k : Nat}, +bias: {U32.to_nat(511) == k : Nat}, +old: {U32.to_nat(o) == Nat.mul(q, 1n+k) : Nat},
    +total: {U32.to_nat(g) == Nat.add(U32.to_nat(p), U32.to_nat(Tar.pad(d))) : Nat},
    +size: N.le(U32.to_nat(d), U32.to_nat(Tar.pad(d))), +keep: N.le(k, r),
    +room: N.le(Nat.add(U32.to_nat(g), r), U32.to_nat(lim))) ->
    &after: Nat -> {U32.to_nat(g) == Nat.mul(after, 1n+k) : Nat} & N.le(1n+U32.to_nat(U32.shrn(o, 9n)), U32.to_nat(U32.shrn(g, 9n))):
  +x = Nat.div(Nat.add(U32.to_nat(d), k), 1n+k)
  +e = Pad.pad_nat(k, d, scale, bias, payload_end(p, g, d, r, lim, k, total, size, keep, room))
  Align.advance_room(o, g, p, d, q, k, scale, old, Pos.advance(o, p, q, 1n+k, old, hp), total, x, e)

