import Base
import ./pure.bend as Sigv4
import ./xml.bend as Xml
import ./rearrangement.bend as R

# Query fields can be reordered, but their spellings are case-sensitive.
# Header names can change case. Moving a header past a different lowercase
# name is harmless; the relative order of values with the same name matters.
law canonical_normalization:
  for +service: String
  for +method: String
  for +path: String
  for +q1: String
  for +q2: String
  for +a: List<&2,R.Field()>
  for +b: List<&2,R.Field()>
  for +hash: String
  for +query_edits: R.Change
  for +header_edits: R.Change
  for qs: R.Rearrange(String,R.QuerySpelling,R.QueryAcross,query_edits,String.split(q1,'&'),String.split(q2,'&'))
  for hs: R.Rearrange(R.Field(),R.HeaderSpelling,R.HeaderAcross,header_edits,a,b)
  {Sigv4.canonical(service,method,path,q1,a,hash) == Sigv4.canonical(service,method,path,q2,b,hash) : String}

def Line(s: String) -> Data:
  match s:
    case SNil{}:
      Unit
    case SCon{Chr{c}, t}:
      +Sigma<{U32.is_eq(c, 10) == False{} : Bool}, _ => Line(t)>

# Date and scope use LF as their field delimiter; the final digest has no delimiter.
# This is a serialization law. Digest and HMAC behavior is trusted to the foreign
# crypto implementation, and no collision-resistance claim is made here.
law string_to_sign_injective:
  for +d1: String
  for +s1: String
  for +h1: String
  for +d2: String
  for +s2: String
  for +h2: String
  for ld1: Line(d1)
  for ls1: Line(s1)
  for ld2: Line(d2)
  for ls2: Line(s2)
  for same: {Sigv4.to_sign(d1, s1, h1) == Sigv4.to_sign(d2, s2, h2) : String}
  {(d1, (s1, h1)) == (d2, (s2, h2)) : String & (String & String)}

type XmlCharRule is Data:
  Scalar{value: U32}
  Range{first: U32, last: U32}

def xml_char_admits(+c: U32, rule: XmlCharRule) -> Bool:
  match rule:
    case Scalar{v}:
      U32.is_eq(c, v)
    case Range{lo, hi}:
      U32.is_le(lo, c) && U32.is_le(c, hi)

def xml_char_any(+c: U32, rules: List<&2, XmlCharRule>) -> Bool:
  match rules:
    case Nil{}:
      False{}
    case Con{r, t}:
      xml_char_admits(c, r) || xml_char_any(c, t)

# XML 1.0 Char production: the three control characters and three closed ranges.
def legal_xml_char(c: U32) -> Bool:
  xml_char_any(c, [Scalar{9}, Scalar{10}, Scalar{13}, Range{32, 55295}, Range{57344, 65533}, Range{65536, 1114111}])

law xml_decimal_char_exact:
  for c: U32
  {Xml.ent("#" ++ U32.show(c)) == Bool.pick(Maybe<&2, U32>, legal_xml_char(c), Some{c}, None{}) : Maybe<&2, U32>}
