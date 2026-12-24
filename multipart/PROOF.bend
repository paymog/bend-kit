import Base
import ./chunk-shipped-proof.bend as Shipped
import ./LAWS.bend as Laws
import ./reject-proof.bend as Reject
import ./multipart.bend as Mp
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

import ./roundtrip-proof.bend as Roundtrip
import ./encode-frame-proof.bend as Enc
import ./wire-frame-proof.bend as Wire

def Laws.roundtrip_parts(boundary, parts, bound, cap, wide, actual_cap, valid_boundary, delimiter_fits, terminator_fits, encodable, lossless, headers_fit, octets, frame_fits):
  Roundtrip.run(parts, boundary, bound, cap, wide, actual_cap, valid_boundary, delimiter_fits, terminator_fits,
    lossless, headers_fit, octets, frame_fits, Enc.allowed_pair(parts, Wire.delimiter(boundary), bound, encodable))

def Laws.chunk_invariance(boundary, chunks, bound, ceiling, word_limit, wide, delimiter_fits, stream_fits, canonical):
  Shipped.run(boundary, chunks, bound, ceiling, word_limit, wide, delimiter_fits, stream_fits, canonical)

def Laws.rejects_unsafe_part(boundary, index, reason, parts, bad):
  Reject.encode(index, reason, boundary, parts, bad)

def Laws.rejects_invalid_boundary(boundary, parts, bad):
  %Equal.sym(Bool, Mp.boundary.ok(boundary), False{}, bad) :
    {Mp.encode.if(_, boundary, parts) == Fail{"multipart: boundary must be 1 to 70 RFC 2046 bchars, not ending in a space"} : Result<&1, &1, String, Bytes.Bytes>}
  {==}
