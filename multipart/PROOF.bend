import Base
import ./LAWS.bend as Laws
import ./reject-proof.bend as Reject
import ./multipart.bend as Mp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

import ./roundtrip-proof.bend as Roundtrip
import ./encode-frame-proof.bend as Enc
import ./wire-frame-proof.bend as Wire
import ./chunk-concat-proof.bend as Chunk
import ./chunk-start-proof.bend as Start
import ./chunk-merge-proof.bend as Merge

def Laws.roundtrip_parts(boundary, parts, bound, cap, wide, actual_cap, valid_boundary, delimiter_fits, terminator_fits, encodable, lossless, headers_fit, octets, frame_fits):
  Roundtrip.run(parts, boundary, bound, cap, wide, actual_cap, valid_boundary, delimiter_fits, terminator_fits,
    lossless, headers_fit, octets, frame_fits, Enc.allowed_pair(parts, Wire.delimiter(boundary), bound, encodable))

def Laws.chunk_invariance(boundary, chunks, bound, wide, delimiter_fits, stream_fits, canonical):
  Start.merge_ready(~Merge.merge, boundary, bound, chunks, wide, delimiter_fits, stream_fits, Chunk.safe_pair(chunks, canonical))

def Laws.encode_escapes_name():
  {==}

def Laws.rejects_unsafe_part(boundary, index, reason, parts, bad):
  Reject.encode(index, reason, boundary, parts, bad)

def Laws.rejects_invalid_boundary(boundary, parts, bad):
  %Equal.sym(Bool, Mp.boundary.ok(boundary), False{}, bad) :
    {Mp.encode.if(_, boundary, parts) == Fail{"multipart: boundary must be 1 to 70 RFC 2046 bchars, not ending in a space"} : Result<&1, &1, String, Bytes.Bytes>}
  {==}

def Laws.preamble_epilogue():
  {==}

def Laws.decode_boundary_prefix_is_data():
  {==}

def Laws.decode_missing_name():
  {==}

def Laws.decode_no_headers():
  {==}

def Laws.decode_not_form_data():
  {==}

def Laws.decode_truncated():
  {==}
