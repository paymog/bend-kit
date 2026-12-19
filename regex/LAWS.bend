import Base
import ./regex.bend as R
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./syntax_model.bend as Syntax
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./capture-proof.bend as Capture
import ./capture-loop-compiled-proof.bend as Closure
import ../encoding/encoding.bend as Encoding
import ../encoding/utf8-spec.bend as UTF8
import ./backtrack-model.bend as Backtrack
import ./lexer-model.bend as Lex

# A compiled bit engine returns the same verdict as the String VM.
law string_engines_agree:
  for pat: String
  for re: R.Regex
  for compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}
  for s: String
  for limit: Nat
  for capacity: {limit == L.pow2(32n) : Nat}
  for fits: N.lt(String.length(s), limit)
  {R.is_match.bits(re, s) == None{} : Maybe<&2, Bool>} |
    {R.is_match.bits(re, s) == Some{R.is_match.vm(re, s)} : Maybe<&2, Bool>}

# The shipped routers preserve every capture, including unset groups and misses.
law utf8_find_agrees:
  for pat: String
  for re: R.Regex
  for compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}
  for s: String
  for valid: UTF8.scalars(s)
  for input_limit: Nat
  for input_capacity: {input_limit == L.pow2(32n) : Nat}
  for input_fits: N.lt(Nat.add(String.length(UTF8.encode(s)), 3n), input_limit)
  for program_limit: Nat
  for program_capacity: {program_limit == L.pow2(31n) : Nat}
  for pattern_fits: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), program_limit)
  for program_fits: N.lt(Closure.cfuel(re), program_limit)
  {R.find.bytes(re, Encoding.utf8.encode(s)) == (Encoding.utf8.encode(s), Capture.result(s, R.find(re, s))) :
    Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, R.Span>>>}

# Disable only literal filtering, not required-byte or reverse routing.
def without_literal(re: R.Regex) -> R.Regex:
  R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, reverse, _, _, _} = re
  R.Regex{prog, fuel, slots, start, lead, bits, asc, plain, must, reverse, None{}, None{}, False{}}

law string_literal_prefilter_invariant:
  for pat: String
  for re: R.Regex
  for compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}
  for s: String
  for input_limit: Nat
  for input_capacity: {input_limit == L.pow2(32n) : Nat}
  for input_fits: N.lt(String.length(s), input_limit)
  for program_limit: Nat
  for program_capacity: {program_limit == L.pow2(31n) : Nat}
  for program_fits: N.lt(Closure.cfuel(re), program_limit)
  {R.find(re, s) == R.find(without_literal(re), s) : Maybe<&2, List<&2, Maybe<&2, R.Span>>>}

law utf8_literal_prefilter_invariant:
  for pat: String
  for re: R.Regex
  for compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}
  for s: String
  for valid: UTF8.scalars(s)
  for input_limit: Nat
  for input_capacity: {input_limit == L.pow2(32n) : Nat}
  for input_fits: N.lt(Nat.add(String.length(UTF8.encode(s)), 3n), input_limit)
  for program_limit: Nat
  for program_capacity: {program_limit == L.pow2(31n) : Nat}
  for pattern_fits: N.lt(Nat.add(Nat.add(String.length(pat), 2n), 1n), program_limit)
  for program_fits: N.lt(Closure.cfuel(re), program_limit)
  {R.find.bytes(re, Encoding.utf8.encode(s)) == R.find.bytes(without_literal(re), Encoding.utf8.encode(s)) :
    Bytes.Bytes & Maybe<&2, List<&2, Maybe<&2, R.Span>>>}

# Try roots from left to right and exhaust a branch before trying its sibling.
# The reference interprets the compiled instructions without Pike or prefilters.
law leftmost_first_captures:
  for pat: String
  for re: R.Regex
  for compiled: {R.compile(pat) == Some{re} : Maybe<&2, R.Regex>}
  for s: String
  for input_limit: Nat
  for input_capacity: {input_limit == L.pow2(32n) : Nat}
  for input_fits: N.lt(String.length(s), input_limit)
  for program_limit: Nat
  for program_capacity: {program_limit == L.pow2(31n) : Nat}
  for program_fits: N.lt(Closure.cfuel(re), program_limit)
  {R.find(re, s) == Backtrack.spans(re, s) : Maybe<&2, List<&2, Maybe<&2, R.Span>>>}

law lexer_tokens_agree:
  for pat: String
  {R.lex.tokens(pat) == Lex.tokens(pat) : Maybe<&2, List<&2, R.Tok>>}

law compile_accepts_syntax:
  for pat: String
  {Maybe.is_some(&2, R.Regex, R.compile(pat)) == Syntax.well_formed(pat) : Bool}
