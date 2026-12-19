import Base
import ./url.bend as Url
import ./LAWS.bend as Laws

import ./pct-roundtrip-proof.bend as Pct
import ./resolve-dots-proof.bend as Dots
import ./show-proof.bend as Show

def Laws.percent_path_roundtrip(s, octets):
  Pct.roundtrip(s, octets)

def Laws.absolute_roundtrip(a, valid):
  Show.parse(a, valid)

def Laws.resolve_absolute_roundtrip(base, a, valid):
  Show.resolves(base, a, valid)

def Laws.resolve_local_dot_free(ref, base, local):
  Dots.resolve(ref, base, local)
