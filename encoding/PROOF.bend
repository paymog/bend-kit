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

def Laws.utf8_rfc_mixed():
  {==}

def Laws.utf8_rfc_korean():
  {==}

def Laws.utf8_rfc_japanese():
  {==}

def Laws.utf8_rfc_bom():
  {==}

def Laws.utf8_bad_lead():
  {==}

def Laws.utf8_reprocess():
  {==}

def Laws.utf8_truncated():
  {==}

def Laws.utf8_overlong():
  {==}

def Laws.utf8_surrogate():
  {==}
