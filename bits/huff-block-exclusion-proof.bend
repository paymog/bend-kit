import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./huff-block-slots-proof.bend as Live
import ./huff-physical-stride-proof.bend as P
import ./huff-reserve-proof.bend as R
import ./huff-reserve-fresh-proof.bend as Fresh
import ./huff-root-slots-proof.bend as Root
import ./huff-secondary-separation-proof.bend as Sep
import ./huff-secondary-slot-proof.bend as Slot

def collision(+x: U32, +y: U32, +used: U32, +w: Nat, +d: Nat, +limit: Nat, +n: Nat, +i: Nat, +s: Nat, +o: Nat, +q: Nat,
    a: Live.Live<x, used, w, d, limit>, b: Live.Live<y, used, w, d, limit>,
    h: P.At<n, U32.to_nat(Slot.base(y)), i, s, q, w>, distinct: Fresh.Apart(x, y),
    small: N.lt(o, w), eq: {Nat.add(U32.to_nat(Slot.base(x)), o) == q : Nat}) -> Empty:
  Live.Live{+r, +xbase, +xp, +xr, +xa, xd, xb} = a
  Live.Live{+t, +ybase, +yp, +yr, +ya, yd, yb} = b
  P.At{+rank, ok, inside, address} = h
  +a0 = U32.to_nat(Slot.base(x))
  +b0 = U32.to_nat(Slot.base(y))
  +offset = Nat.add(i, Nat.mul(rank, s))
  +physical : {Nat.add(a0, o) == Nat.add(b0, offset) : Nat} = Equal.trans(Nat, Nat.add(a0, o), q, Nat.add(b0, offset), eq,
    Equal.sym(Nat, Nat.add(b0, offset), q, address))
  +same : {Nat.add(Nat.mul(r, w), o) == Nat.add(Nat.mul(t, w), offset) : Nat} = (
    %xa : {Nat.add(_, o) == Nat.add(Nat.mul(t, w), offset) : Nat}
    %ya : {Nat.add(a0, o) == Nat.add(_, offset) : Nat}
    physical)
  Sep.no_overlap(Nat.is_lt(r, t), Nat.is_lt(t, r), r, t, w, o, offset, {==}, {==}, small, inside,
    equal_rank => distinct(Sep.same_rank(x, y, xbase, ybase, r, t, w, equal_rank, xp, yp, xr, yr),
      (%Equal.sym(U32, x, R.pointer(xbase), xp) : {U32.is_eq(_, 0) == False{} : Bool}; Root.flag(U32.is_eq(R.pointer(xbase), 0), xbase, {==}))), same)
