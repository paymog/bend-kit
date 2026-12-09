import Base
import ./pure.bend as J
import ./frame-proof.bend as Frame
import ./crc-proof.bend as CRC
import ./crc-bytes-proof.bend as CRCBytes
import ./wire-model.bend as W
import ./wire-proof.bend as Wire
import ./wire-packed-proof.bend as PackedWire
import ./wire-step-proof.bend as Step
import ../bytes/append-proof.bend as Packed
import ../bytes/lane-proof.bend as Lane
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def raw(+len: U32, +p: Step.Octets()) -> Step.Octets():
  Wire.wire_header(len, U32.not(len), J.list.crc(p), p)

def codes_frame(+len: U32, +inv: U32, +sum: U32, +p: String) ->
    {Wire.codes(Frame.head_text(len, inv, sum) ++ p) == Wire.wire_header(len, inv, sum, Wire.codes(p)) : Step.Octets()}:
  +a = Lane.lanes(4n, len)
  +b = Lane.lanes(4n, inv)
  +c = Lane.lanes(4n, sum)
  %Equal.sym(Step.Octets(), Wire.codes((a ++ (b ++ c)) ++ p), W.cat(Wire.codes(a ++ (b ++ c)), Wire.codes(p)), Wire.codes_cat(a ++ (b ++ c), p)) : {_ == Wire.wire_header(len, inv, sum, Wire.codes(p)) : Step.Octets()}
  %Equal.sym(Step.Octets(), Wire.codes(a ++ (b ++ c)), W.cat(Wire.codes(a), Wire.codes(b ++ c)), Wire.codes_cat(a, b ++ c)) : {W.cat(_, Wire.codes(p)) == Wire.wire_header(len, inv, sum, Wire.codes(p)) : Step.Octets()}
  %Equal.sym(Step.Octets(), Wire.codes(b ++ c), W.cat(Wire.codes(b), Wire.codes(c)), Wire.codes_cat(b, c)) : {W.cat(W.cat(Wire.codes(a), _), Wire.codes(p)) == Wire.wire_header(len, inv, sum, Wire.codes(p)) : Step.Octets()}
  {==}

def frame_bound(+len: U32, +limit: Nat, h: N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit)) ->
    N.lt(Nat.add(U32.to_nat(len), 3n), limit):
  N.lt_of_le_of_lt(Nat.add(U32.to_nat(len), 3n), Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit,
    N.add_le_add_right(U32.to_nat(len), Nat.add(12n, U32.to_nat(len)), 3n, N.le_add_left(U32.to_nat(len), 12n)), h)

def wire(+len: U32, +t: Tree.Tree<U32>, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))) == raw(len, PackedWire.data(len, t)) : Step.Octets()}:
  +p = Packed.to_string(len, t)
  +sum = CRC.crc(len, t)
  +xs = Wire.codes(p)
  %Equal.sym(String, Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)})), Frame.head_text(len, U32.not(len), sum) ++ p, Frame.frame_text(len, t, limit, hc, hn, hu)) : {Wire.codes(_) == raw(len, xs) : Step.Octets()}
  %CRCBytes.checksum(len, t, limit, hc, frame_bound(len, limit, hn), hu) : {Wire.codes(Frame.head_text(len, U32.not(len), sum) ++ p) == Wire.wire_header(len, U32.not(len), _, xs) : Step.Octets()}
  codes_frame(len, U32.not(len), sum, p)

def data_length(+len: U32, +t: Tree.Tree<U32>, +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(U32.to_nat(len), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {W.len(PackedWire.data(len, t)) == U32.to_nat(len) : Nat}:
  +s = PackedWire.LocalText(len, t)
  %Equal.sym(String, Packed.to_string(len, t), s, PackedWire.text(len, t, hc, limit, hn, hu)) : {W.len(Wire.codes(_)) == U32.to_nat(len) : Nat}
  %Equal.sym(Nat, W.len(Wire.codes(s)), String.length(s), Wire.codes_length(s)) : {_ == U32.to_nat(len) : Nat}
  PackedWire.local_length(len, t, hc, limit, hn, hu)

def raw_with_rest(+len: U32, +p: Step.Octets(), +rest: Step.Octets()) ->
    {W.cat(raw(len, p), rest) == Wire.wire_header(len, U32.not(len), J.list.crc(p), W.cat(p, rest)) : Step.Octets()}:
  {==}

def symbolic_size(+len: U32, +k: Nat, +eq: {k == U32.to_nat(len) : Nat}) -> {U32.from_nat(k) == len : U32}:
  +h : N.lt(k, L.pow2(32n)) = (
    %Equal.sym(Nat, k, U32.to_nat(len), eq) : N.lt(_, L.pow2(32n))
    L.u32_to_nat_lt(len))
  L.u32_to_nat_inj(U32.from_nat(k), len, (
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, L.u32_to_from_nat(k, h)) : {_ == U32.to_nat(len) : Nat}
    eq))

def lift_full(+fuel: Nat, +len: U32, +p: Step.Octets(), +rest: Step.Octets(), +eq: {W.len(p) == U32.to_nat(len) : Nat}) ->
    {W.lift(1n+fuel, W.cat(raw(len, p), rest)) == W.cat(J.list.frame(p), W.lift(fuel, rest)) : Step.Octets()}:
  +inv = U32.not(len)
  +sum = J.list.crc(p)
  +tail = W.lift(fuel, rest)
  %Equal.sym(Step.Octets(), W.cat(raw(len, p), rest), Wire.wire_header(len, inv, sum, W.cat(p, rest)), raw_with_rest(len, p, rest)) :
    {W.lift(1n+fuel, _) == W.cat(J.list.frame(p), tail) : Step.Octets()}
  %Equal.sym(U32, U32.from_nat(W.len(p)), len, symbolic_size(len, W.len(p), eq)) : {W.lift(1n+fuel, Wire.wire_header(len, inv, sum, W.cat(p, rest))) == W.cat(W.cat(J.list.head(_, sum), p), tail) : Step.Octets()}
  Wire.lift_frame_of(fuel, len, inv, sum, p, rest, Equal.sym(Nat, W.len(p), U32.to_nat(len), eq))

def lift_frame(+fuel: Nat, +len: U32, +t: Tree.Tree<U32>, +rest: Step.Octets(), +hc: PackedWire.Canon(len, t), +limit: Nat,
    +hn: N.lt(Nat.add(Nat.add(12n, U32.to_nat(len)), 3n), limit), +hu: N.le(limit, L.pow2(32n))) ->
    {W.lift(1n+fuel, W.cat(Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))), rest)) == W.cat(J.list.frame(PackedWire.data(len, t)), W.lift(fuel, rest)) : Step.Octets()}:
  +p = PackedWire.data(len, t)
  %Equal.sym(Step.Octets(), Wire.codes(Bytes.to_string(J.frame(Bytes.Bytes{len, Tree.reify(U32, t)}))), raw(len, p), wire(len, t, hc, limit, hn, hu)) :
    {W.lift(1n+fuel, W.cat(_, rest)) == W.cat(J.list.frame(p), W.lift(fuel, rest)) : Step.Octets()}
  lift_full(fuel, len, p, rest, data_length(len, t, hc, limit, frame_bound(len, limit, hn), hu))
