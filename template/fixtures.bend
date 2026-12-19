# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./template.bend as T

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def put(m: Map<&2, T.Value>, k: String, v: T.Value) -> Map<&2, T.Value>:
  Map.set(&2, T.Value, m, k, v)

def ctx() -> Map<&2, T.Value>:
  m0 = put(Map.new(&2, T.Value), "name", T.VStr{"<b>Ann & \"Bo\" 'C'</b>"})
  m1 = put(m0, "items", T.VList{[T.VStr{"a"}, T.VStr{"b"}, T.VStr{"c"}]})
  m2 = put(m1, "user", T.VMap{put(Map.new(&2, T.Value), "id", T.VStr{"7"})})
  m3 = put(m2, "none", T.VList{[]})
  put(m3, "off", T.VBool{False{}})

def render(src: String) -> Result<&2, &2, String, String>:
  T.render_text(src, ctx())

def nodes(r: Result<&2, &2, String, List<&2, T.Node>>) -> List<&2, T.Node>:
  match r:
    case Fail{m}:
      Nil{}
    case Done{n}:
      n

def part(m: Map<&2, List<&2, T.Node>>, k: String, src: String) -> Map<&2, List<&2, T.Node>>:
  Map.set(&2, List<&2, T.Node>, m, k, nodes(T.parse(src)))

def parts() -> Map<&2, List<&2, T.Node>>:
  p0 = part(Map.new(&2, List<&2, T.Node>), "row", "<li>{{.}}</li>\n")
  p1 = part(p0, "user", "id={{id}}")
  part(p1, "box", "<li>\n{{user.id}}\n</li>\n")

def runp.of(r: Result<&2, &2, String, List<&2, T.Node>>) -> Result<&2, &2, String, String>:
  match r:
    case Fail{m}:
      Fail{m}
    case Done{n}:
      Done{T.render_with(n, ctx(), parts())}

def runp(src: String) -> Result<&2, &2, String, String>:
  runp.of(T.parse(src))

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(r: Result<&2, &2, String, String>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.str(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.str(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("escape_entity_twice", T.escape("&amp;"), "&amp;amp;")
    fx("triple_raw", show.t1(render("{{{name}}}")), show.t1(Done{"<b>Ann & \"Bo\" 'C'</b>"}))
    fx("amp_raw", show.t1(render("{{& name}}")), show.t1(Done{"<b>Ann & \"Bo\" 'C'</b>"}))
    fx("missing_empty", show.t1(render("[{{nope}}]")), show.t1(Done{"[]"}))
    fx("dotted", show.t1(render("{{user.id}}")), show.t1(Done{"7"}))
    fx("dotted_no_fallback", show.t1(render("{{#user}}{{user.name}}{{/user}}")), show.t1(Done{""}))
    fx("loop", show.t1(render("{{#items}}<{{.}}>{{/items}}")), show.t1(Done{"<a><b><c>"}))
    fx("section_map", show.t1(render("{{#user}}id={{id}}{{/user}}")), show.t1(Done{"id=7"}))
    fx("section_outer_lookup", show.t1(render("{{#user}}{{{name}}}{{/user}}")), show.t1(Done{"<b>Ann & \"Bo\" 'C'</b>"}))
    fx("section_false", show.t1(render("a{{#off}}b{{/off}}c")), show.t1(Done{"ac"}))
    fx("section_empty_list", show.t1(render("a{{#none}}b{{/none}}c")), show.t1(Done{"ac"}))
    fx("inverted_empty", show.t1(render("{{^none}}empty{{/none}}{{^items}}full{{/items}}")), show.t1(Done{"empty"}))
    fx("comment", show.t1(render("a{{! hidden }}b")), show.t1(Done{"ab"}))
    fx("standalone_lines", show.t1(render("<ul>\n  {{#items}}\n  <li>{{.}}</li>\n  {{/items}}\n</ul>\n")), show.t1(Done{"<ul>\n  <li>a</li>\n  <li>b</li>\n  <li>c</li>\n</ul>\n"}))
    fx("inline_section_keeps_line", show.t1(render(" {{#off}}x{{/off}} \n")), show.t1(Done{"  \n"}))
    fx("unclosed_section", show.t1(render("{{#items}}x")), show.t1(Fail{"unclosed section: items"}))
    fx("mismatched_close", show.t1(render("{{#items}}x{{/user}}")), show.t1(Fail{"close tag does not match its section: user"}))
    fx("unclosed_tag", show.t1(render("a {{name")), show.t1(Fail{"unclosed tag"}))
    fx("partial_without_map", show.t1(render("a{{> part}}b")), show.t1(Done{"ab"}))
    fx("partial_missing", show.t1(runp("[{{>nope}}]")), show.t1(Done{"[]"}))
    fx("partial_caller_context", show.t1(runp("{{#user}}<{{>user}}>{{/user}}")), show.t1(Done{"<id=7>"}))
    fx("partial_in_loop", show.t1(runp("<ul>\n{{#items}}\n{{>row}}\n{{/items}}\n</ul>\n")), show.t1(Done{"<ul>\n<li>a</li>\n<li>b</li>\n<li>c</li>\n</ul>\n"}))
    fx("partial_standalone_indent", show.t1(runp("<ul>\n  {{>box}}\n</ul>\n")), show.t1(Done{"<ul>\n  <li>\n  7\n  </li>\n</ul>\n"}))
    fx("partial_default_delims", show.t1(runp("{{=<% %>=}}<%>user%>")), show.t1(Done{"id="}))
    fx("delims_switch", show.t1(render("{{=<% %>=}}<%#items%>(<%.%>)<%/items%>{{x}}")), show.t1(Done{"(a)(b)(c){{x}}"}))
    fx("delims_back", show.t1(render("{{= | | =}}|user.id||={{ }}=|{{user.id}}")), show.t1(Done{"77"}))
    fx("delims_triple", show.t1(render("{{=<% %>=}}<%{name}%>")), show.t1(Done{"<b>Ann & \"Bo\" 'C'</b>"}))
    fx("delims_standalone", show.t1(render("a\n  {{=<% %>=}}\nb<%user.id%>\n")), show.t1(Done{"a\nb7\n"}))
    fx("delims_bad", show.t1(render("{{=<%=}}")), show.t1(Fail{"bad set delimiters"}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 29 fixtures")
