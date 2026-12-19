import Base
import ./template.bend as T
import ./unescape-proof.bend as Inverse
import ./tag-proof.bend as Tag
import ./nesting-proof.bend as Nesting

def clean.c(lt: Bool, gt: Bool, quot: Bool, apos: Bool, rest: Bool) -> Bool:
  match lt:
    case True{}:
      False{}
    case False{}:
      match gt:
        case True{}:
          False{}
        case False{}:
          match quot:
            case True{}:
              False{}
            case False{}:
              match apos:
                case True{}:
                  False{}
                case False{}:
                  rest

# s holds no <, >, ", or '.
def clean(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{y}, t}:
      +c = {y : U32}
      clean.c(U32.is_eq(c, 60), U32.is_eq(c, 62), U32.is_eq(c, 34), U32.is_eq(c, 39), clean(t))

def ent(+s: String) -> Bool:
  String.starts_with(s, "amp;") || String.starts_with(s, "lt;") || String.starts_with(s, "gt;") || String.starts_with(s, "quot;") || String.starts_with(s, "#39;")

def amp_ok.c(amp: Bool, +t: String, rest: Bool) -> Bool:
  match amp:
    case True{}:
      Bool.and(ent(t), rest)
    case False{}:
      rest

# Every & in s starts &amp;, &lt;, &gt;, &quot;, or &#39;.
def amp_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{y}, +t}:
      +c = {y : U32}
      amp_ok.c(U32.is_eq(c, 38), t, amp_ok(t))

# For every string, escape leaves no <, >, ", or '.
law escape_clean:
  for s: String
  {clean(T.escape(s)) == True{} : Bool}

# For every string, each & that escape writes starts a character reference.
law escape_amp_entity:
  for s: String
  {amp_ok(T.escape(s)) == True{} : Bool}

# Escape is reversible, including source text that already contains entities.
law escape_roundtrip:
  for s: String
  {Inverse.unescape(T.escape(s)) == s : String}

# The renderer's contribution for an escaped tag is safe for every resolved
# value, even inside a section or partial.
law escaped_value_clean:
  for value: Maybe<&2, T.Value>
  {Bool.and(clean(T.show(False{}, value)), amp_ok(T.show(False{}, value))) == True{} : Bool}

# A single ordinary variable tag renders exactly the escaped bound string.
law var_escaped:
  for ctx: Map<&2, T.Value>
  for name: String
  for value: String
  for delimiter_free: Tag.no_close(name)
  for plain: Tag.ordinary(name)
  for unpadded: {String.trim(name) == name : String}
  for bound: {T.lookup(T.path.of(name), [T.VMap{ctx}]) == Some{T.VStr{value}} : Maybe<&2, T.Value>}
  {T.render_text("{{" ++ (name ++ "}}"), ctx) == Done{T.escape(value)} : Result<&2, &2, String, String>}

# The parser succeeds exactly when lexing succeeds and the resulting section
# tags close in order with no unmatched names left.
law parser_well_nested:
  for source: String
  {Nesting.accepted(T.parse(source)) == Nesting.well_nested(source) : Bool}
