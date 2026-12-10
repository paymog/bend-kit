import Base
import ./LAWS.bend as Laws
import ./bounds-proof.bend as Bounds

def Laws.decoded_payloads_fit(b, es, accepted):
  Bounds.accepted(b, es, accepted)
