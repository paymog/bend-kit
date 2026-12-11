import Base
import ./LAWS.bend as Laws
import ./reject-proof.bend as Reject
import ./multipart.bend as Mp
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def Laws.encode_two():
  {==}

def Laws.encode_escapes_name():
  {==}

def Laws.roundtrip_two():
  {==}

def Laws.roundtrip_escaped_name():
  {==}

def Laws.roundtrip_binary():
  {==}

def Laws.rejects_unsafe_part(boundary, index, reason, parts, bad):
  Reject.encode(index, reason, boundary, parts, bad)

def Laws.rejects_invalid_boundary(boundary, parts, bad):
  %Equal.sym(Bool, Mp.boundary.ok(boundary), False{}, bad) :
    {Mp.encode.if(_, boundary, parts) == Fail{"multipart: boundary must be 1 to 70 RFC 2046 bchars, not ending in a space"} : Result<&1, &1, String, Bytes.Bytes>}
  {==}

def Laws.chunks_split_delimiter():
  {==}

def Laws.chunks_split_headers():
  {==}

def Laws.chunks_false_delimiter():
  {==}

def Laws.preamble_epilogue():
  {==}

def Laws.decode_boundary_prefix_is_data():
  {==}

def Laws.chunks_boundary_prefix_is_data():
  {==}

def Laws.decode_missing_name():
  {==}

def Laws.decode_no_headers():
  {==}

def Laws.decode_not_form_data():
  {==}

def Laws.decode_truncated():
  {==}
