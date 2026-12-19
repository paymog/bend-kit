import Base
import ./csv.bend as Csv
import ./LAWS.bend as Laws
import ./parse-bounds-proof.bend as Bounds
import ./cursor-iteration-proof.bend as Iteration
import ./roundtrip-native-proof.bend as Roundtrip
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as NatP

def Laws.cursor_agrees_with_parse(b):
  Iteration.agreement(b)

def Laws.roundtrip(rs, canonical, room):
  +limit = Lemmas.pow2(32n)
  +fit = NatP.le_refl(limit)
  Roundtrip.prove(rs, limit, fit, room, Roundtrip.rows(limit, fit, {==}, rs, canonical))

def Laws.parse_failure_in_bounds(b):
  Bounds.parse(b)

def Laws.cursor_offsets_absolute(c):
  Bounds.cursor(c)
