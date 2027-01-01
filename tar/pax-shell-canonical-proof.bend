import Base
import ./header-proof.bend as H
import ./pax-decimal-proof.bend as Dec
import ./pax-record-write-proof.bend as R
import ../bytes/append-proof.bend as Packed
import ../bytes/put-proof.bend as Put
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def text(s: String, +len: U32, +t: Tree.Tree<U32>, +j: U32,
    +h: Put.Canon(len, t), fit: Put.Fits(String.length(s), len, j, True{}),
    +limit: Nat, +need: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) -> Put.Canon(len, H.text(s, t, j)):
  match s fit:
    case SNil{} _: h
    case SCon{Chr{+v}, +tail} Tuple{at, rest}:
      text(tail, len, Packed.poke(t, j, v), U32.add(j, 1), Put.poke_canon(len, t, j, v, h, at, limit, need, hu), rest, limit, need, hu)

def digits_same(f: Nat, +t: Tree.Tree<U32>, +j: U32, +v: U32) -> {Put.digits_t(f, t, j, v) == Dec.put(f, t, j, v) : Tree.Tree<U32>}:
  match f:
    case 0n: {==}
    case 1n+ +k:
      digits_same(k, Packed.poke(t, j, Dec.digit(v)), U32.sub(j, 1), U32.div(v, 10))

def prefix(+len: U32, +d: U32, +lim: Nat, +room: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    fit: N.le(U32.to_nat(d), U32.to_nat(len))) -> Put.Canon(len, R.prefix(len, d)):
  +f = U32.to_nat(d)
  +t = Packed.alloc(len)
  %digits_same(f, t, U32.sub(d, 1), len) : Put.Canon(len, _)
  Put.digits_canon(f, len, t, U32.sub(d, 1), len, Put.alloc_canon(len, lim, room, hu), Put.fits_end(f, len, d, 0n, {==}, fit), lim, room, hu)

def shell(+len: U32, +d: U32, +lim: Nat, +room: N.lt(Nat.add(U32.to_nat(len), 3n), lim), +hu: N.le(lim, L.pow2(32n)),
    digit_fit: N.le(U32.to_nat(d), U32.to_nat(len)), key_fit: N.le(Nat.add(U32.to_nat(d), 6n), U32.to_nat(len)),
    newline_fit: {U32.is_lt(U32.sub(len, 1), len) == True{} : Bool}) -> Put.Canon(len, R.shell(len, d)):
  +p = R.prefix(len, d)
  +a = R.text(len, d)
  Put.poke_canon(len, a, U32.sub(len, 1), 10,
    text(" path=", len, p, d, prefix(len, d, lim, room, hu, digit_fit), Put.fits_up(6n, len, d, key_fit), lim, room, hu), newline_fit, lim, room, hu)
