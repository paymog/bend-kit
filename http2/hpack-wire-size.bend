import Base
import ./hpack.bend as Hp
import ./hpack-integer-wire.bend as Int
import ./hpack-representation-wire.bend as Tag
import ./hpack-packed-literal.bend as Pack
import ./frame-bytes-proof.bend as Wire
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as MNat

def tail(+n: Nat, +v: U32, +active: Bool) -> MNat.le(String.length(Hp.integer.tail(n, v, active)), n):
  match n active:
    case 0n False{}: {==}
    case 0n True{}: {==}
    case 1n+j False{}: {==}
    case 1n+j True{}:
      MNat.succ_le_succ(String.length(Hp.integer.tail(j, U32.shrn(v, 7n), U32.is_ge(v, 128))), j,
        tail(j, U32.shrn(v, 7n), U32.is_ge(v, 128)))

def encoded(small: Bool, +prefix: U32, +mask: U32, +v: U32) -> MNat.le(String.length(Int.text(small, prefix, mask, v)), 6n):
  match small:
    case True{}: {==}
    case False{}:
      +r = U32.sub(v, mask)
      MNat.succ_le_succ(String.length(Hp.integer.tail(5n, r, True{})), 5n, tail(5n, r, True{}))

def integer(+tag: Tag.Tag, +v: U32) -> MNat.le(String.length(Tag.text(tag, v)), 6n):
  encoded(Tag.small(tag, v), Tag.prefix(tag), Tag.mask(tag), v)

def literal(+huff: Bool, +n: U32) -> Nat:
  Nat.add(String.length(Pack.length.text(huff, n)), U32.to_nat(n))

def load(+huff: Bool, m: Maybe<&1, Bytes.Bytes>) -> Nat:
  match m:
    case None{}: 0n
    case Some{b}: literal(huff, Wire.size(b))

def name(+huff: Bool, +s: String) -> Nat:
  load(huff, Pack.payload.encode(huff, s))

def line(+huff: Bool, f: Hp.Field) -> Nat:
  Hp.Field{n, v, mode} = f
  6n+Nat.add(name(huff, n), name(huff, v))

def fields(+huff: Bool, xs: List<&2, Hp.Field>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{f, tail}: Nat.add(line(huff, f), fields(huff, tail))

def room(+a: Nat, +b: Nat, +limit: Nat,
    le: MNat.le(a, b), bound: MNat.lt(Nat.add(b, 3n), limit)) -> MNat.lt(Nat.add(a, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), limit, MNat.add_le_add_right(a, b, 3n, le), bound)

def prefix.room(+tag: Tag.Tag, +v: U32, +lim: Nat, fit: MNat.lt(9n, lim)) ->
    MNat.lt(Nat.add(String.length(Tag.text(tag, v)), 3n), lim):
  room(String.length(Tag.text(tag, v)), 6n, lim, integer(tag, v), fit)
