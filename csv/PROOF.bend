import Base
import ./csv.bend as Csv
import ./LAWS.bend as Laws
import ./parse-bounds-proof.bend as Bounds
import ./cursor-iteration-proof.bend as Iteration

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

def Laws.empty_input():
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

def Laws.encode_none():
  {==}

def Laws.encode_quotes_when_needed():
  {==}

def Laws.round_trip_plain():
  {==}

def Laws.round_trip_special():
  {==}

def Laws.empty_line_has_no_fields():
  {==}

def Laws.single_quoted_empty():
  {==}

def Laws.encode_one_empty_field():
  {==}

def Laws.encode_zero_fields():
  {==}

def Laws.round_trip_empty_rows():
  {==}

def Laws.parse_failure_in_bounds(b):
  Bounds.parse(b)

def Laws.cursor_offsets_absolute(c):
  Bounds.cursor(c)
