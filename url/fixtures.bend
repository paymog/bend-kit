# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./url.bend as Url

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t3(v: Url.Abs) -> String:
  match v:
    case Url.Abs{x0, x1, x2, x3}:
      "Abs{" ++ show.str(x0) ++ ", " ++ show.str(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ show.str(x3) ++ "}"

def show.t2(m: Maybe<&2, Url.Abs>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def show.origin(m: Maybe<&2, Url.Url>) -> String:
  match m:
    case None{}: "None"
    case Some{u}: Url.encode(u)

def origin(s: String) -> String:
  show.origin(Url.parse(s))

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("escaped_delimiters", origin("/a%3Fb?z=x=y&a%26b=%3D"), "/a%3Fb?a%26b=%3D&z=x%3Dy")
    fx("bad_path_escape", origin("/a%2?b=c"), "None")
    fx("bad_pair_escape", origin("/?a=1&bad=%&b&%G=x&a=2"), "/?a=2&b=")
    fx("path_without_query", origin("/%25a%20b"), "/%25a%20b")
    fx("empty_query", origin("/?"), "/")
    fx("empty_field", origin("/?&"), "/?=")
    fx("form_space", Url.form(Map.set(&2, String, Map.new(&2, String), "q", "a b")), "q=a%20b")
    fx("pct_space", show.t1(Url.pct.decode("%20")), show.t1(Some{" "}))
    # RFC 9112 §3.2.1: an empty path is sent as "/"; http's default port is 80.
    fx("abs_basic", show.t2(Url.absolute("http://example.com")), show.t2(Some{Url.Abs{"http", "example.com", 80, "/"}}))
    # RFC 3986 §3.1, §3.2.2: scheme and host are case-insensitive; §3.5 the fragment is dropped.
    fx("abs_full", show.t2(Url.absolute("HTTP://Example.COM:8080/a/b?x=1#top")), show.t2(Some{Url.Abs{"http", "example.com", 8080, "/a/b?x=1"}}))
    fx("abs_query_only", show.t2(Url.absolute("http://h?x=1")), show.t2(Some{Url.Abs{"http", "h", 80, "/?x=1"}}))
    # §3.2.3: an empty port is the default port.
    fx("abs_empty_port", show.t2(Url.absolute("http://h:/x")), show.t2(Some{Url.Abs{"http", "h", 80, "/x"}}))
    fx("abs_userinfo_rejects", show.t2(Url.absolute("http://u:p@h/")), show.t2(None{}))
    # RFC 9110 §4.2.1: an http URI with an empty host is invalid.
    fx("abs_empty_host_rejects", show.t2(Url.absolute("http:///x")), show.t2(None{}))
    fx("abs_port_range_rejects", show.t2(Url.absolute("http://h:65536/")), show.t2(None{}))
    fx("abs_port_digits_rejects", show.t2(Url.absolute("http://h:8o/")), show.t2(None{}))
    fx("abs_relative_rejects", show.t2(Url.absolute("example.com/x")), show.t2(None{}))
    fx("abs_unknown_scheme_rejects", show.t2(Url.absolute("ftp://h/")), show.t2(None{}))
    # RFC 3986 §5.4: examples against base http://a/b/c/d;p?q ('ab_' are §5.4.2).
    fx("resolve_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g"}}))
    fx("resolve_dot_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "./g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g"}}))
    fx("resolve_g_slash", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g/")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g/"}}))
    fx("resolve_abs_path", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "/g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_net_path", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "//g")), show.t2(Some{Url.Abs{"http", "g", 80, "/"}}))
    fx("resolve_query", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "?y")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/d;p?y"}}))
    fx("resolve_g_query", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g?y")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g?y"}}))
    fx("resolve_frag", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "#s")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/d;p?q"}}))
    fx("resolve_g_frag", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g#s")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g"}}))
    fx("resolve_g_query_frag", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g?y#s")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g?y"}}))
    fx("resolve_semi", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, ";x")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/;x"}}))
    fx("resolve_g_semi", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g;x")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g;x"}}))
    fx("resolve_empty", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/d;p?q"}}))
    fx("resolve_dot", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, ".")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/"}}))
    fx("resolve_dot_slash", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "./")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/"}}))
    fx("resolve_up", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "..")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/"}}))
    fx("resolve_up_slash", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/"}}))
    fx("resolve_up_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/g"}}))
    fx("resolve_up2", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../..")), show.t2(Some{Url.Abs{"http", "a", 80, "/"}}))
    fx("resolve_up2_slash", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../../")), show.t2(Some{Url.Abs{"http", "a", 80, "/"}}))
    fx("resolve_up2_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_ab_up3_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../../../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_ab_up4_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "../../../../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_ab_root_dot", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "/./g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_ab_root_up", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "/../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/g"}}))
    fx("resolve_ab_g_dot", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g.")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g."}}))
    fx("resolve_ab_dot_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, ".g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/.g"}}))
    fx("resolve_ab_g_dotdot", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g..")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g.."}}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("resolve_ab_dotdot_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "..g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/..g"}}))
    fx("resolve_ab_dot_up_g", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "./../g")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/g"}}))
    fx("resolve_ab_g_dot_end", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "./g/.")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g/"}}))
    fx("resolve_ab_g_dot_h", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g/./h")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g/h"}}))
    fx("resolve_ab_g_up_h", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g/../h")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/h"}}))
    fx("resolve_ab_params_dot", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g;x=1/./y")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g;x=1/y"}}))
    fx("resolve_ab_params_up", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g;x=1/../y")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/y"}}))
    fx("resolve_ab_query_dots", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "g?y/./x")), show.t2(Some{Url.Abs{"http", "a", 80, "/b/c/g?y/./x"}}))
    fx("resolve_absolute", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "HTTPS://x.y/z?1")), show.t2(Some{Url.Abs{"https", "x.y", 443, "/z?1"}}))
    # fetch can follow only http(s).
    fx("resolve_other_scheme", show.t2(Url.resolve(Url.Abs{"http", "a", 80, "/b/c/d;p?q"}, "mailto:a@b")), show.t2(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    IO.print("PASS 56 fixtures")
