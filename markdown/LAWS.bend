import Base
import ./markdown.bend as M

# ---- what safe mode may write

def within(+c: U32, +lo: U32, +hi: U32) -> Bool:
  U32.is_ge(c, lo) && U32.is_le(c, hi)

# A character an href or src value may hold besides a character reference: an ASCII letter or digit, or one of !#$%&'()*+,-./:;=?@_~.
def url_char(+c: U32) -> Bool:
  ((within(c, 65, 90) || within(c, 97, 122)) || within(c, 48, 57)) || U32.is_eq(c, 33) || within(c, 35, 47) || U32.is_eq(c, 58) || U32.is_eq(c, 59) || U32.is_eq(c, 61) || U32.is_eq(c, 63) || U32.is_eq(c, 64) || U32.is_eq(c, 95) || U32.is_eq(c, 126)

def lower(+c: U32) -> U32:
  Bool.pick(U32, within(c, 65, 90), (c + 32 : U32), c)

# s starts with p, ASCII case aside; p is lower case.
def starts_ci(p: String, s: String) -> Bool:
  match p:
    case SNil{}:
      True{}
    case SCon{Chr{a}, pt}:
      match s:
        case SNil{}:
          False{}
        case SCon{Chr{b}, st}:
          U32.is_eq(lower(b), a) && starts_ci(pt, st)

# The URLs cmark's safe mode refuses: javascript:, vbscript:, file:, and data: other than a PNG, GIF, JPEG, or WebP image.
def bad_url(+v: String) -> Bool:
  +img = starts_ci("data:image/png", v) || starts_ci("data:image/gif", v) || starts_ci("data:image/jpeg", v) || starts_ci("data:image/webp", v)
  Bool.not(img) && (starts_ci("javascript:", v) || starts_ci("vbscript:", v) || starts_ci("file:", v) || starts_ci("data:", v))

# The tags the renderer writes, each attribute value left out.
def tags() -> List<&2, String>:
  ["p", "/p", "h1", "/h1", "h2", "/h2", "h3", "/h3", "h4", "/h4", "h5", "/h5", "h6", "/h6",
   "pre", "/pre", "code", "code class=\"\"", "/code", "hr /", "br /", "blockquote", "/blockquote",
   "ul", "/ul", "ol", "ol start=\"\"", "/ol", "li", "/li",
   "input disabled=\"\" type=\"\"", "input checked=\"\" disabled=\"\" type=\"\"",
   "table", "/table", "thead", "/thead", "tbody", "/tbody", "tr", "/tr",
   "th", "th align=\"\"", "/th", "td", "td align=\"\"", "/td",
   "em", "/em", "strong", "/strong", "del", "/del",
   "a href=\"\"", "a href=\"\" title=\"\"", "/a",
   "img src=\"\" alt=\"\" /", "img src=\"\" alt=\"\" title=\"\" /",
   "!-- raw HTML omitted --"]

def known(+t: String, ts: List<&2, String>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{h, rest}:
      String.eq(t, h) || known(t, rest)

# A reader of HTML, one code point at a time. tag is the tag read so far, without < and attribute values. val is an href or src value read so far, reversed.
type Q is Data:
  QText{}
  QTag{tag: String}
  QAttr{tag: String}
  QUrl{tag: String, val: String}
  QAmp{back: Q}
  QRef{need: String, back: Q}
  QFail{}

def push(+c: U32, q: Q) -> Q:
  match q:
    case QUrl{tag, v}:
      QUrl{tag, SCon{Chr{c}, v}}
    case _:
      q

# What must follow &c for a character reference: &amp;, &lt;, &gt;, &quot;, or &#x27;. Empty when none can.
def ref.need(+c: U32) -> String:
  Bool.pick(String, U32.is_eq(c, 97), "mp;", Bool.pick(String, U32.is_eq(c, 108), "t;", Bool.pick(String, U32.is_eq(c, 103), "t;", Bool.pick(String, U32.is_eq(c, 113), "uot;", Bool.pick(String, U32.is_eq(c, 35), "x27;", "")))))

def ref.go(need: String, back: Q) -> Q:
  match need:
    case SNil{}:
      QFail{}
    case SCon{h, t}:
      QRef{SCon{h, t}, back}

def ref.next(t: String, back: Q) -> Q:
  match t:
    case SNil{}:
      back
    case SCon{h, r}:
      QRef{SCon{h, r}, back}

def ref.step(ok: Bool, t: String, back: Q) -> Q:
  match ok:
    case True{}:
      ref.next(t, back)
    case False{}:
      QFail{}

def text.step(lt: Bool, amp: Bool, gt: Bool, quot: Bool) -> Q:
  match lt:
    case True{}:
      QTag{SNil{}}
    case False{}:
      match amp:
        case True{}:
          QAmp{QText{}}
        case False{}:
          match gt:
            case True{}:
              QFail{}
            case False{}:
              match quot:
                case True{}:
                  QFail{}
                case False{}:
                  QText{}

def tag.step(gt: Bool, quot: Bool, +c: U32, +tag: String) -> Q:
  match gt:
    case True{}:
      Bool.pick(Q, known(tag, tags()), QText{}, QFail{})
    case False{}:
      match quot:
        case True{}:
          Bool.pick(Q, String.ends_with(tag, " href=") || String.ends_with(tag, " src="), QUrl{tag ++ "\"", SNil{}}, QAttr{tag ++ "\""})
        case False{}:
          QTag{tag ++ SCon{Chr{c}, SNil{}}}

def attr.step(amp: Bool, quot: Bool, lt: Bool, gt: Bool, +tag: String) -> Q:
  match amp:
    case True{}:
      QAmp{QAttr{tag}}
    case False{}:
      match quot:
        case True{}:
          QTag{tag ++ "\""}
        case False{}:
          match lt:
            case True{}:
              QFail{}
            case False{}:
              match gt:
                case True{}:
                  QFail{}
                case False{}:
                  QAttr{tag}

def url.close(bad: Bool, +tag: String) -> Q:
  match bad:
    case True{}:
      QFail{}
    case False{}:
      QTag{tag ++ "\""}

def url.step(amp: Bool, ok: Bool, quot: Bool, +c: U32, +tag: String, v: String) -> Q:
  match amp:
    case True{}:
      QAmp{QUrl{tag, SCon{'&', v}}}
    case False{}:
      match ok:
        case True{}:
          QUrl{tag, SCon{Chr{c}, v}}
        case False{}:
          match quot:
            case True{}:
              url.close(bad_url(String.reverse(v)), tag)
            case False{}:
              QFail{}

def step(q: Q, +c: U32) -> Q:
  match q:
    case QText{}:
      text.step(U32.is_eq(c, 60), U32.is_eq(c, 38), U32.is_eq(c, 62), U32.is_eq(c, 34))
    case QTag{tag}:
      tag.step(U32.is_eq(c, 62), U32.is_eq(c, 34), c, tag)
    case QAttr{tag}:
      attr.step(U32.is_eq(c, 38), U32.is_eq(c, 34), U32.is_eq(c, 60), U32.is_eq(c, 62), tag)
    case QUrl{tag, v}:
      url.step(U32.is_eq(c, 38), url_char(c), U32.is_eq(c, 34), c, tag, v)
    case QAmp{back}:
      ref.go(ref.need(c), push(c, back))
    case QRef{need, back}:
      match need:
        case SNil{}:
          QFail{}
        case SCon{Chr{x}, t}:
          ref.step(U32.is_eq(c, x), t, push(c, back))
    case QFail{}:
      QFail{}

def run(s: String, q: Q) -> Q:
  match s:
    case SNil{}:
      q
    case SCon{Chr{y}, t}:
      run(t, step(q, y))

def is_text(q: Q) -> Bool:
  match q:
    case QText{}:
      True{}
    case _:
      False{}

# s is HTML that holds only the renderer's own tags. Outside tags, s holds no raw <, >, or ", and each & starts &amp;, &lt;, &gt;, &quot;, or &#x27;. An attribute value holds no raw <, >, or " either, with the same references. An href or src value holds only url_char characters and references, so no space or control character can hide its scheme, and bad_url refuses it.
def html_ok(s: String) -> Bool:
  is_text(run(s, QText{}))

# Headline: for every input, with or without the GitHub extensions, safe mode writes no raw HTML tag and no URL that cmark's safe mode refuses, and every character of text, titles, alt text, and attribute values reaches the output escaped. to_html_safe is the case gfm = False.
law safe_html:
  for gfm: Bool
  for s: String
  {html_ok(M.to_html_with(M.Opts{True{}, gfm}, s)) == True{} : Bool}

def gfm(s: String) -> String:
  M.to_html_with(M.Opts{False{}, True{}}, s)
