import Base
import ./base58.bend as B58

# Every code is an octet, below 256.
def Octets(s: String) -> Type:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, t}:
      {U32.is_lt(c, 256) == True{} : Bool} & Octets(t)

# Every octet string decodes back from its Base58 text, leading NULs included.
law roundtrip:
  for +s: String
  for ok: Octets(s)
  {B58.decode(B58.encode(s)) == Some{s} : Maybe<&2, String>}

# Decode accepts only the text that encode makes: whatever it decodes encodes back to the same text.
law canonical:
  for +s: String
  for +o: String
  for h: {B58.decode(s) == Some{o} : Maybe<&2, String>}
  {B58.encode(o) == s : String}
