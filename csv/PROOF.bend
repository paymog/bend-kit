import Base
import ./csv.bend as Csv
import ./LAWS.bend as Laws
import ./parse-bounds-proof.bend as Bounds
import ./cursor-iteration-proof.bend as Iteration
import ./roundtrip-native-proof.bend as Roundtrip
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as NatP

def Laws.rfc_crlf_records():
  {==}

def Laws.rfc_last_line_end_optional():
  {==}

def Laws.rfc_quoted_fields():
  {==}

def Laws.rfc_quoted_line_break():
  {==}

def Laws.rfc_doubled_quote():
  {==}

def Laws.only_quotes():
  {==}

def Laws.lf_and_lone_cr_end_records():
  {==}

def Laws.empty_fields():
  {==}

def Laws.trailing_comma():
  {==}

def Laws.quoted_empty():
  {==}

def Laws.octets_kept():
  {==}

def Laws.bad_quote_in_unquoted():
  {==}

def Laws.bad_text_after_closing_quote():
  {==}

def Laws.bad_unclosed_quote():
  {==}

def Laws.bad_offset_is_absolute():
  {==}

def Laws.cursor_agrees_with_parse(b):
  Iteration.agreement(b)

def Laws.cursor_bad_after_good_row():
  {==}

def Laws.encode_plain():
  {==}

def Laws.empty_line_has_no_fields():
  {==}

def Laws.single_quoted_empty():
  {==}

def Laws.encode_one_empty_field():
  {==}

def Laws.encode_zero_fields():
  {==}

def Laws.roundtrip(rs, canonical, room):
  +limit = Lemmas.pow2(32n)
  +fit = NatP.le_refl(limit)
  Roundtrip.prove(rs, limit, fit, room, Roundtrip.rows(limit, fit, {==}, rs, canonical))

def Laws.parse_failure_in_bounds(b):
  Bounds.parse(b)

def Laws.cursor_offsets_absolute(c):
  Bounds.cursor(c)
