import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./multipart.bend as Mp
import ./reject-proof.bend as Reject
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./encode-frame-proof.bend as Enc
import ./decode-run-proof.bend as Run
import ./wire-frame-proof.bend as Wire
import ./packed-wire-proof.bend as Packet
import ./roundtrip-proof.bend as Roundtrip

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

def txt(s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def opt(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "-"
    case Some{s}:
      s

# A part as name|filename|ctype|body; "-" for none.
def part.show(p: Mp.Part) -> String:
  Mp.Part{n, f, c, b} = p
  n ++ "|" ++ opt(f) ++ "|" ++ opt(c) ++ "|" ++ Bytes.to_string(b) ++ ";"

def parts.show(ps: List<&1, Mp.Part>) -> String:
  match ps:
    case Nil{}:
      SNil{}
    case Con{p, t}:
      part.show(p) ++ parts.show(t)

def decoded(r: Result<&1, &1, String, List<&1, Mp.Part>>) -> String:
  match r:
    case Fail{e}:
      "!" ++ e
    case Done{ps}:
      parts.show(ps)

def encoded(r: Result<&1, &1, String, Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "!" ++ e
    case Done{b}:
      Bytes.to_string(b)

# WHATWG: '"', CR, and LF in a name are percent-escaped, and decoding undoes it.
law encode_escapes_name:
  {encoded(Mp.encode("B", [Mp.Part{"a\"b\r\n", None{}, None{}, txt("")}])) == "--B\r\nContent-Disposition: form-data; name=\"a%22b%0D%0A\"\r\n\r\n\r\n--B--\r\n" : String}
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

# Delimiters and header blocks split across chunks are still found.
law chunks_split_delimiter:
  {decoded(Mp.decode.chunks("B", [txt("--B\r\nContent-Disposition: form-data; name=a\r\n\r\nxy\r\n-"), txt("-"), txt("B--\r\n")])) == "a|-|-|xy;" : String}

law chunks_split_headers:
  {decoded(Mp.decode.chunks("B", [txt("--B\r\nContent-Dispo"), txt("sition: form-data; name=\"a\"\r"), txt("\n\r\nv\r\n--B--")])) == "a|-|-|v;" : String}

# A near-delimiter held back at a chunk end is released as body when it does not complete.
law chunks_false_delimiter:
  {decoded(Mp.decode.chunks("B", [txt("--B\r\nContent-Disposition: form-data; name=a\r\n\r\nx\r\n-"), txt("-C\r\n--B--")])) == "a|-|-|x\r\n--C;" : String}

# RFC 2046 §5.1.1: preamble and epilogue are ignored; transport padding may follow a boundary.
law preamble_epilogue:
  {decoded(Mp.decode("B", txt("junk\r\n--B \t\r\ncontent-disposition: FORM-DATA; filename=\"f\"; name=\"a;b\"\r\nX-Other: 1\r\n\r\nv\r\n--B--\r\nafter"))) == "a;b|f|-|v;" : String}

# RFC 2046 §5.1.1: a delimiter is CRLF "--" boundary then "--" or padding and CRLF. With boundary B,
# "\r\n--Bextra" is data, in the preamble and in a body, whole or split just after the prefix.
law decode_boundary_prefix_is_data:
  {decoded(Mp.decode("B", txt("--Bx\r\n--B\r\nContent-Disposition: form-data; name=a\r\n\r\nx\r\n--Bextra\r\ny\r\n--B--"))) == "a|-|-|x\r\n--Bextra\r\ny;" : String}

law chunks_boundary_prefix_is_data:
  {decoded(Mp.decode.chunks("B", [txt("--B\r\nContent-Disposition: form-data; name=a\r\n\r\nx\r\n--B"), txt("extra\r\ny\r\n--B"), txt("--")])) == "a|-|-|x\r\n--Bextra\r\ny;" : String}

law decode_missing_name:
  {decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: form-data\r\n\r\nv\r\n--B--"))) == "!multipart: part has no name" : String}

law decode_no_headers:
  {decoded(Mp.decode("B", txt("--B\r\n\r\nv\r\n--B--"))) == "!multipart: part has no Content-Disposition" : String}

law decode_not_form_data:
  {decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: attachment; name=a\r\n\r\nv\r\n--B--"))) == "!multipart: Content-Disposition is not form-data" : String}

law decode_truncated:
  {decoded(Mp.decode("B", txt("--B\r\nContent-Disposition: form-data; name=a\r\n\r\nv"))) == "!multipart: body ends before the close delimiter" : String}
