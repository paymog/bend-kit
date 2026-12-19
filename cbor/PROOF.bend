import Base
import ./LAWS.bend as Laws
import ./encode-proof.bend as Enc
import ./bridge-proof.bend as Bridge

def Laws.encode_totality(v):
  Enc.encode.ok(v)

def Laws.roundtrip(v, limit, fits, ok, bound):
  Bridge.roundtrip(v, limit, fits, ok, bound)
