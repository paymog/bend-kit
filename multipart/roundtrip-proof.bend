import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./multipart.bend as Mp
import ./encode-frame-proof.bend as Enc
import ./packed-append-proof.bend as Bytes
import ./packed-concat-proof.bend as Cat
import ./packed-wire-proof.bend as Packet
import ./decode-all-proof.bend as Decode
import ./decode-run-proof.bend as Run
import ./wire-frame-proof.bend as Wire

def decoded(+b: String, r: Result<&1, &1, String, B.Bytes>) -> Result<&1, &1, String, List<&1, Mp.Part>>:
  match r:
    case Fail{e}: Fail{e}
    case Done{v}: Mp.decode(b, v)

def linked(+ps: List<&2, Enc.Part>, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, boundary: {Mp.boundary.ok(b) == True{} : Bool}, +nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    encode: Enc.Allowed(ps, Wire.delimiter(b), bound), packed: Enc.Allowed(ps, Wire.delimiter(b), bound),
    decode: Enc.Allowed(ps, Wire.delimiter(b), bound) & Enc.Allowed(ps, Wire.delimiter(b), bound),
    names: Wire.Lossless(ps, b), headers: Run.Capped(ps, cap), octets: Packet.Octets(ps, b),
    +fit: N.lt(Nat.add(String.length(Wire.text(ps, b)), 10n), bound)) ->
    {decoded(b, Mp.encode(b, Enc.parts(ps))) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}:
  +s = String.length(Wire.text(ps, b))
  +room : Bytes.room(s, bound) = N.lt_of_le_of_lt(Nat.add(s, 3n), Nat.add(s, 10n), bound, N.add_le_add_left(3n, 10n, s, {==}), fit)
  +v = Cat.concat(Enc.pieces(ps, b, Nil{}))
  %Equal.sym(Result<&1, &1, String, B.Bytes>, Mp.encode(b, Enc.parts(ps)), Done{Bytes.wire(v)}, Enc.encode_forward(b, ps, bound, wide, boundary, nf, encode)) :
    {decoded(b, _) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}
  Decode.decode_split(ps, v, b, bound, cap, wide, cap_actual, nf, nf4, decode, names, headers, fit, Packet.packet(ps, b, bound, wide, room, packed, octets))

def split(+ps: List<&2, Enc.Part>, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, boundary: {Mp.boundary.ok(b) == True{} : Bool}, +nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    names: Wire.Lossless(ps, b), headers: Run.Capped(ps, cap), octets: Packet.Octets(ps, b),
    fit: N.lt(Nat.add(String.length(Wire.text(ps, b)), 10n), bound),
    first: Enc.Allowed(ps, Wire.delimiter(b), bound) & Enc.Allowed(ps, Wire.delimiter(b), bound),
    last: Enc.Allowed(ps, Wire.delimiter(b), bound) & Enc.Allowed(ps, Wire.delimiter(b), bound)) ->
    {decoded(b, Mp.encode(b, Enc.parts(ps))) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}:
  (encode, pack) = first
  linked(ps, b, bound, cap, wide, cap_actual, boundary, nf, nf4, encode, pack, last, names, headers, octets, fit)

def run(+ps: List<&2, Enc.Part>, +b: String, +bound: Nat, +cap: U32, +wide: N.le(bound, L.pow2(32n)),
    cap_actual: {Mp.MAX_HEAD() == cap : U32}, boundary: {Mp.boundary.ok(b) == True{} : Bool}, +nf: N.lt(String.length(Wire.delimiter(b)), bound), nf4: N.lt(4n, bound),
    names: Wire.Lossless(ps, b), headers: Run.Capped(ps, cap), octets: Packet.Octets(ps, b),
    fit: N.lt(Nat.add(String.length(Wire.text(ps, b)), 10n), bound),
    allowed: Enc.Allowed(ps, Wire.delimiter(b), bound) & Enc.Allowed(ps, Wire.delimiter(b), bound)) ->
    {decoded(b, Mp.encode(b, Enc.parts(ps))) == Done{Enc.parts(ps)} : Result<&1, &1, String, List<&1, Mp.Part>>}:
  (left, right) = allowed
  split(ps, b, bound, cap, wide, cap_actual, boundary, nf, nf4, names, headers, octets, fit,
    Enc.allowed_pair(ps, Wire.delimiter(b), bound, left), Enc.allowed_pair(ps, Wire.delimiter(b), bound, right))
