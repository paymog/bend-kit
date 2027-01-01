import Base
import ./url.bend as Url

import ./pct-roundtrip-proof.bend as Pct
import ./resolve-dots-proof.bend as Dots
import ./show-proof.bend as Show

# The percent codec operates on octets, not Unicode code points above 255.
law percent_path_roundtrip:
  for +s: String
  for octets: Pct.Octets(s)
  {Url.pct.decode(Url.pct.encode_path(s)) == Some{s} : Maybe<&2, String>}

law absolute_roundtrip:
  for +a: Url.Abs
  for valid: Show.Valid(a)
  {Url.absolute(Url.show(a)) == Some{a} : Maybe<&2, Url.Abs>}

law resolve_absolute_roundtrip:
  for +base: Url.Abs
  for +a: Url.Abs
  for valid: Show.Valid(a)
  {Url.resolve(base, Url.show(a)) == Some{a} : Maybe<&2, Url.Abs>}

# RFC 3986 §5.2.2 removes dot segments when resolving a nonempty local
# path. Absolute and network references pass their paths through, and
# a local empty path is clean exactly when the inherited base path is.
law resolve_local_dot_free:
  for +ref: String
  for +base: Url.Abs
  for local: Dots.LocalPath(ref, base)
  Dots.CleanResult(Url.resolve(base, ref))
