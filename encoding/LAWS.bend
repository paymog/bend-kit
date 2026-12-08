import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./encoding.bend as Enc
import ./utf8-spec.bend as Spec
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N

# Three spare octets keep the packed buffer's round-up inside U32.
law utf8_roundtrip:
  for +s: String
  for +limit: Nat
  for fit: N.le(limit, Lemmas.pow2(32n))
  for bound: N.lt(Nat.add(String.length(Spec.encode(s)), 3n), limit)
  for valid: Spec.scalars(s)
  {Enc.utf8.decode(Enc.utf8.encode(s)) == s : String}

# Every byte string decodes to Unicode scalars by the WHATWG replacement rules.
law utf8_decode_total:
  for b: Bytes.Bytes
  {Enc.utf8.decode(b) == Spec.decode(Spec.octets(b)) : String} & Spec.scalars(Enc.utf8.decode(b))

# Exactly the RFC 3629 encoding of the input scalars: shortest forms, no surrogates.
law utf8_encode_valid:
  for +s: String
  for +limit: Nat
  for fit: N.le(limit, Lemmas.pow2(32n))
  for bound: N.lt(Nat.add(String.length(Spec.encode(s)), 3n), limit)
  for valid: Spec.scalars(s)
  {Spec.octets(Enc.utf8.encode(s)) == Spec.encode(s) : String}

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

# RFC 3629 §7's byte vectors, independent of the executable specification.
law utf8_rfc_mixed:
  {Bytes.to_string(Enc.utf8.encode("A≢Α.")) == octets([65, 226, 137, 162, 206, 145, 46]) : String}

law utf8_rfc_korean:
  {Bytes.to_string(Enc.utf8.encode("한국어")) == octets([237, 149, 156, 234, 181, 173, 236, 150, 180]) : String}

law utf8_rfc_japanese:
  {Bytes.to_string(Enc.utf8.encode("日本語")) == octets([230, 151, 165, 230, 156, 172, 232, 170, 158]) : String}

law utf8_rfc_bom:
  {Bytes.to_string(Enc.utf8.encode("\u{FEFF}\u{233B4}")) == octets([239, 187, 191, 240, 163, 142, 180]) : String}

# WHATWG: bytes that cannot start a sequence decode to U+FFFD.
law utf8_bad_lead:
  {Enc.utf8.decode(Bytes.from_string(octets([255, 65]))) == "\u{FFFD}A" : String}

# WHATWG: a broken sequence yields one U+FFFD and the breaking byte is read again.
law utf8_reprocess:
  {Enc.utf8.decode(Bytes.from_string(octets([195, 65]))) == "\u{FFFD}A" : String}

law utf8_truncated:
  {Enc.utf8.decode(Bytes.from_string(octets([226, 130]))) == "\u{FFFD}" : String}

# RFC 3629 §3: overlong forms and surrogates are not UTF-8.
law utf8_overlong:
  {Enc.utf8.decode(Bytes.from_string(octets([192, 128]))) == "\u{FFFD}\u{FFFD}" : String}

law utf8_surrogate:
  {Enc.utf8.decode(Bytes.from_string(octets([237, 160, 128]))) == "\u{FFFD}\u{FFFD}\u{FFFD}" : String}
