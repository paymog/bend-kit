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

# HTML escaping: text, code, attributes, and URLs.
law escape_text:
  {M.to_html("a < b & \"c\"\n") == "<p>a &lt; b &amp; &quot;c&quot;</p>\n" : String}

law escape_code_span:
  {M.to_html("`<&>`\n") == "<p><code>&lt;&amp;&gt;</code></p>\n" : String}

law escape_code_block:
  {M.to_html("    <a href=\"x\">&</a>\n") == "<pre><code>&lt;a href=&quot;x&quot;&gt;&amp;&lt;/a&gt;\n</code></pre>\n" : String}

law escape_title_quote:
  {M.to_html("[a](/u \"q\\\"x\")\n") == "<p><a href=\"/u\" title=\"q&quot;x\">a</a></p>\n" : String}

law escape_href:
  {M.to_html("[a](<b c?d=1&e=\"f\">)\n") == "<p><a href=\"b%20c?d=1&amp;e=%22f%22\">a</a></p>\n" : String}

law escape_alt:
  {M.to_html("![a & \"b\" <c>](/i)\n") == "<p><img src=\"/i\" alt=\"a &amp; &quot;b&quot; &lt;c&gt;\" /></p>\n" : String}

law alt_line_breaks:
  {M.to_html("![a\nb  \nc\\\nd](/i)\n") == "<p><img src=\"/i\" alt=\"a b c d\" /></p>\n" : String}

law escape_entity_kept:
  {M.to_html("&amp;lt;\n") == "<p>&amp;lt;</p>\n" : String}

law raw_html_kept:
  {M.to_html("<b class=\"x\">&</b>\n") == "<p><b class=\"x\">&amp;</b></p>\n" : String}

def gfm(s: String) -> String:
  M.to_html_with(M.Opts{False{}, True{}}, s)

law gfm_table:
  {gfm("| a | b |\n|:--|--:|\n| 1 < 2 & | `\\|` |\n| y |\n") == "<table>\n<thead>\n<tr>\n<th align=\"left\">a</th>\n<th align=\"right\">b</th>\n</tr>\n</thead>\n<tbody>\n<tr>\n<td align=\"left\">1 &lt; 2 &amp;</td>\n<td align=\"right\"><code>|</code></td>\n</tr>\n<tr>\n<td align=\"left\">y</td>\n<td align=\"right\"></td>\n</tr>\n</tbody>\n</table>\n" : String}

law gfm_table_off:
  {M.to_html("| a |\n| - |\n") == "<p>| a |\n| - |</p>\n" : String}

law gfm_task_list:
  {gfm("- [ ] a\n- [x] b\n") == "<ul>\n<li><input disabled=\"\" type=\"checkbox\"> a</li>\n<li><input checked=\"\" disabled=\"\" type=\"checkbox\"> b</li>\n</ul>\n" : String}

law gfm_strikethrough:
  {gfm("~~a~~ ~b~ ~~~c~~~\n") == "<p><del>a</del> <del>b</del> ~~~c~~~</p>\n" : String}

law gfm_strikethrough_off:
  {M.to_html("~~a~~\n") == "<p>~~a~~</p>\n" : String}

law gfm_autolink:
  {gfm("see www.x.org/a?b=1&c=2. or a@b.co\n") == "<p>see <a href=\"http://www.x.org/a?b=1&amp;c=2\">www.x.org/a?b=1&amp;c=2</a>. or <a href=\"mailto:a@b.co\">a@b.co</a></p>\n" : String}

law gfm_autolink_safe:
  {M.to_html_with(M.Opts{True{}, True{}}, "https://x.org <b>\n") == "<p><a href=\"https://x.org\">https://x.org</a> <!-- raw HTML omitted --></p>\n" : String}

law gfm_tagfilter:
  {gfm("a <script>x</script> <b>\n") == "<p>a &lt;script>x&lt;/script> <b></p>\n" : String}

law safe_data_png_kept:
  {M.to_html_safe("![i](data:image/png;base64,AA)\n") == "<p><img src=\"data:image/png;base64,AA\" alt=\"i\" /></p>\n" : String}

law safe_plain_link_kept:
  {M.to_html_safe("[a](https://x.org/?q=1)\n") == "<p><a href=\"https://x.org/?q=1\">a</a></p>\n" : String}

# A sample of the CommonMark 0.31.2 spec examples; conformance.py runs all of them.
law spec_1:
  {M.to_html("\u{9}foo\u{9}baz\u{9}\u{9}bim\n") == "<pre><code>foo\u{9}baz\u{9}\u{9}bim\n</code></pre>\n" : String}

law spec_12:
  {M.to_html("\\!\\\"\\#\\$\\%\\&\\'\\(\\)\\*\\+\\,\\-\\.\\/\\:\\;\\<\\=\\>\\?\\@\\[\\\\\\]\\^\\_\\`\\{\\|\\}\\~\n") == "<p>!&quot;#$%&amp;'()*+,-./:;&lt;=&gt;?@[\\]^_`{|}~</p>\n" : String}

law spec_25:
  {M.to_html("&nbsp; &amp; &copy; &AElig; &Dcaron;\n&frac34; &HilbertSpace; &DifferentialD;\n&ClockwiseContourIntegral; &ngE;\n") == "<p>\u{A0} &amp; \u{A9} \u{C6} \u{10E}\n\u{BE} \u{210B} \u{2146}\n\u{2232} \u{2267}\u{338}</p>\n" : String}

law spec_43:
  {M.to_html("***\n---\n___\n") == "<hr />\n<hr />\n<hr />\n" : String}

law spec_62:
  {M.to_html("# foo\n## foo\n### foo\n#### foo\n##### foo\n###### foo\n") == "<h1>foo</h1>\n<h2>foo</h2>\n<h3>foo</h3>\n<h4>foo</h4>\n<h5>foo</h5>\n<h6>foo</h6>\n" : String}

law spec_80:
  {M.to_html("Foo *bar*\n=========\n\nFoo *bar*\n---------\n") == "<h1>Foo <em>bar</em></h1>\n<h2>Foo <em>bar</em></h2>\n" : String}

law spec_107:
  {M.to_html("    a simple\n      indented code block\n") == "<pre><code>a simple\n  indented code block\n</code></pre>\n" : String}

law spec_119:
  {M.to_html("```\n<\n >\n```\n") == "<pre><code>&lt;\n &gt;\n</code></pre>\n" : String}

law spec_148:
  {M.to_html("<table><tr><td>\n<pre>\n**Hello**,\n\n_world_.\n</pre>\n</td></tr></table>\n") == "<table><tr><td>\n<pre>\n**Hello**,\n<p><em>world</em>.\n</pre></p>\n</td></tr></table>\n" : String}

law spec_192:
  {M.to_html("[foo]: /url \"title\"\n\n[foo]\n") == "<p><a href=\"/url\" title=\"title\">foo</a></p>\n" : String}

law spec_219:
  {M.to_html("aaa\n\nbbb\n") == "<p>aaa</p>\n<p>bbb</p>\n" : String}

law spec_228:
  {M.to_html("> # Foo\n> bar\n> baz\n") == "<blockquote>\n<h1>Foo</h1>\n<p>bar\nbaz</p>\n</blockquote>\n" : String}

law spec_253:
  {M.to_html("A paragraph\nwith two lines.\n\n    indented code\n\n> A block quote.\n") == "<p>A paragraph\nwith two lines.</p>\n<pre><code>indented code\n</code></pre>\n<blockquote>\n<p>A block quote.</p>\n</blockquote>\n" : String}

law spec_301:
  {M.to_html("- foo\n- bar\n+ baz\n") == "<ul>\n<li>foo</li>\n<li>bar</li>\n</ul>\n<ul>\n<li>baz</li>\n</ul>\n" : String}

law spec_328:
  {M.to_html("`foo`\n") == "<p><code>foo</code></p>\n" : String}

law spec_360:
  {M.to_html("foo_bar_\n") == "<p>foo_bar_</p>\n" : String}

law spec_402:
  {M.to_html("__foo__bar__baz__\n") == "<p><strong>foo__bar__baz</strong></p>\n" : String}

law spec_426:
  {M.to_html("____foo__ bar__\n") == "<p><strong><strong>foo</strong> bar</strong></p>\n" : String}

law spec_482:
  {M.to_html("[link](/uri \"title\")\n") == "<p><a href=\"/uri\" title=\"title\">link</a></p>\n" : String}

law spec_504:
  {M.to_html("[link](\"title\")\n") == "<p><a href=\"%22title%22\">link</a></p>\n" : String}

law spec_526:
  {M.to_html("[foo<https://example.com/?search=](uri)>\n") == "<p>[foo<a href=\"https://example.com/?search=%5D(uri)\">https://example.com/?search=](uri)</a></p>\n" : String}

law spec_572:
  {M.to_html("![foo](/url \"title\")\n") == "<p><img src=\"/url\" alt=\"foo\" title=\"title\" /></p>\n" : String}

law spec_594:
  {M.to_html("<http://foo.bar.baz>\n") == "<p><a href=\"http://foo.bar.baz\">http://foo.bar.baz</a></p>\n" : String}

law spec_613:
  {M.to_html("<a><bab><c2c>\n") == "<p><a><bab><c2c></p>\n" : String}

law spec_633:
  {M.to_html("foo  \nbaz\n") == "<p>foo<br />\nbaz</p>\n" : String}
