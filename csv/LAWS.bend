import Base
import ./csv.bend as Csv
import ./parse-bounds-proof.bend as Bounds
import ./cursor-iteration-proof.bend as Iteration
import ./roundtrip-input.bend as Domain
import ./roundtrip-model.bend as Model
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as NatP

law cursor_agrees_with_parse:
  for b: Bytes.Bytes
  {Csv.parse(b) == Iteration.collect(b) : Iteration.Output()}

# Canonical fields preserve the packed representation as well as the text.
# The byte bound includes the three bytes used when rounding an allocation to words.
law roundtrip:
  for rs: List<&1, List<&1, Bytes.Bytes>>
  for canonical: Domain.Rows(rs)
  for room: NatP.lt(Nat.add(String.length(Model.document(Domain.text(rs))), 3n), Lemmas.pow2(32n))
  {Csv.parse(Csv.encode(rs)) == Done{rs} : Iteration.Output()}

law parse_failure_in_bounds:
  for b: Bytes.Bytes
  Bounds.ResultBounds(Bounds.size(b), Csv.parse(b))

law cursor_offsets_absolute:
  for c: Csv.Cur
  Bounds.NextBounds(Bounds.source.at(c), Bounds.source.len(c), Csv.next(c))
