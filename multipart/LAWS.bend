import Base
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import ./multipart.bend as Mp
import ./reject-proof.bend as Reject
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./encode-frame-proof.bend as Enc
import ./decode-run-proof.bend as Run
import ./wire-frame-proof.bend as Wire
import ./packed-wire-proof.bend as Packet
import ./roundtrip-proof.bend as Roundtrip
import ./packed-append-proof.bend as Packed
import ./packed-concat-proof.bend as Cat
import ./chunk-concat-proof.bend as Chunk
import ./chunk-list-proof.bend as Chunks

# Lossless metadata, canonical body buffers, and representable framing round-trip exactly.
law roundtrip_parts:
  for +boundary: String
  for +parts: List<&2, Enc.Part>
  for +bound: Nat
  for +cap: U32
  for wide: N.le(bound, L.pow2(32n))
  for actual_cap: {Mp.MAX_HEAD() == cap : U32}
  for valid_boundary: {Mp.boundary.ok(boundary) == True{} : Bool}
  for delimiter_fits: N.lt(String.length(Wire.delimiter(boundary)), bound)
  for terminator_fits: N.lt(4n, bound)
  for encodable: Enc.Allowed(parts, Wire.delimiter(boundary), bound)
  for lossless: Wire.Lossless(parts, boundary)
  for headers_fit: Run.Capped(parts, cap)
  for octets: Packet.Octets(parts, boundary)
  for frame_fits: N.lt(Nat.add(String.length(Wire.text(parts, boundary)), 10n), bound)
  {Roundtrip.decoded(boundary, Mp.encode(boundary, Enc.parts(parts))) == Done{Enc.parts(parts)} : Result<&1, &1, String, List<&1, Mp.Part>>}

# Splitting a representable byte stream changes neither parts nor errors.
# Name the dependent signature to keep Bend from normalizing the entire parser
# and the word ceiling while elaborating the law binders.
def ChunkInvariance() -> Type:
  @+boundary:String -> @+chunks:List<&2, Packed.View> -> @+bound:Nat -> @+ceiling:Nat ->
  {ceiling == L.pow2(32n) : Nat} -> N.le(bound, ceiling) ->
  N.lt(String.length(Wire.delimiter(boundary)), bound) ->
  Chunks.Fit(Packet.total(chunks), bound) -> Chunk.Safe(chunks) ->
  {Mp.decode.chunks(boundary, Cat.wires(chunks)) == Mp.decode(boundary, Bytes.concat(Cat.wires(chunks))) : Chunks.Output()}

law chunk_invariance:
  ChunkInvariance()
# A CR or LF in Content-Type, or a delimiter in any part body, prevents encoding.
law rejects_unsafe_part:
  for +boundary: String
  for +index: Nat
  for +reason: Reject.Hazard
  for parts: List<&1, Mp.Part>
  for bad: Reject.at(index, reason, "\r\n--" ++ boundary, parts)
  Reject.refused(~Bytes.Bytes, Mp.encode(boundary, parts))

law rejects_invalid_boundary:
  for +boundary: String
  for -parts: List<&1, Mp.Part>
  for bad: {Mp.boundary.ok(boundary) == False{} : Bool}
  {Mp.encode(boundary, parts) == Fail{"multipart: boundary must be 1 to 70 RFC 2046 bchars, not ending in a space"} : Result<&1, &1, String, Bytes.Bytes>}
