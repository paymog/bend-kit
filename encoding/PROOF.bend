import Base
import ./LAWS.bend as Laws
import ./utf8-decode-proof.bend as Decode
import ./utf8-roundtrip-proof.bend as UTF8

def Laws.utf8_roundtrip(s, limit, fit, bound, valid):
  UTF8.roundtrip(s, limit, fit, bound, valid)

def Laws.utf8_decode_whatwg(b):
  Decode.agrees(b)

def Laws.utf8_encode_valid(s, limit, fit, bound, valid):
  UTF8.encode.octets(s, limit, fit, bound, valid)

def Laws.utf8_ascii():
  {==}

def Laws.utf8_two():
  {==}

def Laws.utf8_three():
  {==}

def Laws.utf8_four():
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
