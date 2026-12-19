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
