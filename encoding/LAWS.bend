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

# Replacement-mode UTF-8 decoder, including reconsumption and end-of-input.
law utf8_decode_whatwg:
  for b: Bytes.Bytes
  {Enc.utf8.decode(b) == Spec.decode(Spec.octets(b)) : String}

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

# RFC 3629 §3: ASCII is one octet, unchanged.
law utf8_ascii:
  {Bytes.to_string(Enc.utf8.encode("GET /")) == "GET /" : String}

# RFC 3629 §3: one example per sequence length.
law utf8_two:
  {Bytes.to_string(Enc.utf8.encode("é")) == octets([195, 169]) : String}

law utf8_three:
  {Bytes.to_string(Enc.utf8.encode("€")) == octets([226, 130, 172]) : String}

law utf8_four:
  {Bytes.to_string(Enc.utf8.encode("😀")) == octets([240, 159, 152, 128]) : String}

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
