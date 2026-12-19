import Base
import ./LAWS.bend as Laws
import ./utf8-decode-proof.bend as Decode
import ./utf8-roundtrip-proof.bend as UTF8

def Laws.utf8_roundtrip(s, limit, fit, bound, valid):
  UTF8.roundtrip(s, limit, fit, bound, valid)

def Laws.utf8_decode_total(b):
  Decode.total(b)

def Laws.utf8_encode_valid(s, limit, fit, bound, valid):
  UTF8.encode.octets(s, limit, fit, bound, valid)
