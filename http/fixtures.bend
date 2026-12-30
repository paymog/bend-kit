# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./pure.bend as Http
import bend-kit-url@0.4.2.0/url.bend as Url
import bend-kit-json@0.9.3.0/json.bend as Json
import bend-kit-bytes@0.4.2.0/bytes.bend as Bytes
import bend-kit-time@0.6.2.0/pure.bend as Time
import bend-kit-int@0.3.1.0/int.bend as Int

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def body_of(f: Http.Frame) -> Maybe<&1, Bytes.Bytes>:
  match f:
    case Http.FrameDone{r}:
      Some{Http.res_body(Some{r})}
    case Http.FrameBad{}:
      None{}
    case Http.FrameMore{}:
      None{}

def hints(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      "HTTP/1.1 100 Continue\r\n\r\n" ++ hints(p)

def gzbytes(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{c, t}:
      SCon{Chr{c}, gzbytes(t)}

# Retry (RFC 9110 §9.2.2, §10.2.3, §15)
# --------------------------------------

def retry_now() -> Time.Instant:
  Time.Instant.of_unix(Int.I64.from_u32(784111775))

# Cookies (RFC 6265bis §5)
# ------------------------

def cookie_now() -> Time.Instant:
  Time.Instant.of_unix(Int.I64.from_u32(784111777))

def cookie_later(secs: U32) -> Time.Instant:
  Time.Instant.of_unix(Int.I64.from_u32((784111777 + secs : U32)))

def cookie_res.go(lines: List<&2, String>, h: Http.Headers) -> Http.Headers:
  match lines:
    case Nil{}:
      h
    case Con{v, t}:
      cookie_res.go(t, Http.add(h, "set-cookie", v))

def cookie_res(lines: List<&2, String>) -> Http.Res:
  Http.Res{200, cookie_res.go(lines, Http.empty()), Bytes.new(0)}

def cookie_jar.of(r: Http.Jar & Http.Res) -> Http.Jar:
  (j, res) = r
  j

# The Cookie value sent to `to`, secs after `from` answered at cookie_now() with these Set-Cookie lines.
def cookie_sent(from: String, lines: List<&2, String>, secs: U32, to: String) -> String:
  Http.header(Http.jar.apply(Http.jar.at(cookie_jar.of(Http.jar.store(Http.jar.new(cookie_now()), from, cookie_res(lines))), cookie_later(secs)), to, Http.empty()), "cookie")

def cookie_after(lines: List<&2, String>, secs: U32) -> String:
  cookie_sent("https://s.example/", lines, secs, "https://s.example/")

def cookie_unix(m: Maybe<&2, Time.Instant>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{Time.Instant{s, n}}:
      Some{Int.I64.to_u32(s)}

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t5.go(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.str(h) ++ " " ++ show.t5.go(t)

def show.t5(xs: List<&2, String>) -> String:
  "[" ++ show.t5.go(xs)

def show.t4.go(xs: List<&2, Http.Field>) -> String:
  match xs:
    case Nil{}:
      "}"
    case Con{Http.Field{k, v}, t}:
      k ++ "=" ++ v ++ " " ++ show.t4.go(t)

def show.t4(m: Http.Headers) -> String:
  "{" ++ show.t4.go(Http.list(m))

def show.t3(v: Http.Req) -> String:
  match v:
    case Http.Req{x0, x1, x2, x3}:
      "Req{" ++ show.str(x0) ++ ", " ++ show.str(x1) ++ ", " ++ show.t4(x2) ++ ", " ++ show.t1(x3) ++ "}"

def show.t2(m: Maybe<&1, Http.Req>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def show.t6(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t8(v: Http.Res) -> String:
  match v:
    case Http.Res{x0, x1, x2}:
      "Res{" ++ U32.show(x0) ++ ", " ++ show.t4(x1) ++ ", " ++ show.t1(x2) ++ "}"

def show.t7(v: Http.Frame) -> String:
  match v:
    case Http.FrameBad{}:
      "FrameBad"
    case Http.FrameMore{}:
      "FrameMore"
    case Http.FrameDone{x0}:
      "FrameDone{" ++ show.t8(x0) ++ "}"

def show.t9(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t1(x) ++ "}"

def show.t11(v: Json.Val) -> String:
  show.t1(Json.encode.bytes(v))

def show.t10(m: Maybe<&1, Json.Val>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t11(x) ++ "}"

def show.t15(v: Url.Abs) -> String:
  match v:
    case Url.Abs{x0, x1, x2, x3}:
      "Abs{" ++ show.str(x0) ++ ", " ++ show.str(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ show.str(x3) ++ "}"

def show.t14(v: Http.Hop) -> String:
  match v:
    case Http.Hop{x0, x1, x2, x3}:
      "Hop{" ++ show.str(x0) ++ ", " ++ show.t15(x1) ++ ", " ++ show.t4(x2) ++ ", " ++ show.t1(x3) ++ "}"

def show.t13(m: Maybe<&1, Http.Hop>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t14(x) ++ "}"

def show.t16(v: Http.Got) -> String:
  match v:
    case Http.GotBad{}:
      "GotBad"
    case Http.GotMore{}:
      "GotMore"
    case Http.GotHead{x0}:
      "GotHead{" ++ show.t3(x0) ++ "}"
    case Http.GotReq{x0}:
      "GotReq{" ++ show.t3(x0) ++ "}"

def show.t18(p: String & String) -> String:
  (a, b) = p
  "(" ++ show.str(a) ++ ", " ++ show.str(b) ++ ")"

def show.t17(m: Maybe<&1, String & String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t18(x) ++ "}"

def show.t20(v: Http.Err) -> String:
  match v:
    case Http.ErrUrl{}:
      "ErrUrl"
    case Http.ErrDns{}:
      "ErrDns"
    case Http.ErrConnect{x0, x1}:
      "ErrConnect{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"
    case Http.ErrTls{x0, x1}:
      "ErrTls{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"
    case Http.ErrRead{x0, x1}:
      "ErrRead{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"
    case Http.ErrWrite{x0, x1}:
      "ErrWrite{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"
    case Http.ErrTimeout{}:
      "ErrTimeout"
    case Http.ErrRedirect{}:
      "ErrRedirect"
    case Http.ErrBad{}:
      "ErrBad"

def show.t19(r: Result<&1, &1, Http.Err, Http.Res>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t20(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t8(v) ++ "}"

def show.t23(v: Http.Dc) -> String:
  match v:
    case Http.DcSize{x0, x1}:
      "DcSize{" ++ U32.show(x0) ++ ", " ++ Bool.show(x1) ++ "}"
    case Http.DcExt{x0}:
      "DcExt{" ++ U32.show(x0) ++ "}"
    case Http.DcSizeLf{x0}:
      "DcSizeLf{" ++ U32.show(x0) ++ "}"
    case Http.DcData{x0}:
      "DcData{" ++ U32.show(x0) ++ "}"
    case Http.DcDataCr{}:
      "DcDataCr"
    case Http.DcDataLf{}:
      "DcDataLf"
    case Http.DcTr{x0}:
      "DcTr{" ++ U32.show(x0) ++ "}"
    case Http.DcDone{}:
      "DcDone"
    case Http.DcBad{}:
      "DcBad"

def show.t22(v: Http.Rb) -> String:
  match v:
    case Http.RbLen{x0}:
      "RbLen{" ++ U32.show(x0) ++ "}"
    case Http.RbChunk{x0}:
      "RbChunk{" ++ show.t23(x0) ++ "}"
    case Http.RbClose{}:
      "RbClose"
    case Http.RbDone{}:
      "RbDone"
    case Http.RbBad{}:
      "RbBad"

def show.t24(v: Http.Po) -> String:
  match v:
    case Http.PoNone{}:
      "PoNone"
    case Http.PoPiece{x0}:
      "PoPiece{" ++ show.t1(x0) ++ "}"
    case Http.PoReady{x0}:
      "PoReady{" ++ show.t1(x0) ++ "}"
    case Http.PoEnd{}:
      "PoEnd"
    case Http.PoBad{x0}:
      "PoBad{" ++ show.t20(x0) ++ "}"

def show.t21(v: Http.Pc) -> String:
  match v:
    case Http.Pc{x0, x1}:
      "Pc{" ++ show.t22(x0) ++ ", " ++ show.t24(x1) ++ "}"

def show.t25(p: Result<&1, &1, Http.Err, Http.Res> & Maybe<&2, String>) -> String:
  (a, b) = p
  "(" ++ show.t19(a) ++ ", " ++ show.t6(b) ++ ")"

def show.t26.go(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.t26.go(t)

def show.t26(xs: List<&2, U32>) -> String:
  "[" ++ show.t26.go(xs)

def show.t28(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t27.go(xs: List<&2, Maybe<&2, U32>>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t28(h) ++ " " ++ show.t27.go(t)

def show.t27(xs: List<&2, Maybe<&2, U32>>) -> String:
  "[" ++ show.t27.go(xs)

def show.t29.go(xs: List<&2, Bool>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      Bool.show(h) ++ " " ++ show.t29.go(t)

def show.t29(xs: List<&2, Bool>) -> String:
  "[" ++ show.t29.go(xs)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 9112 §6.3 (6): response Content-Length is the body.
    fx("parse_res_body", show.t1(Http.res_body(Http.parse_res("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"))), show.t1(Bytes.from_string("ok")))
    # RFC 9112 §8: a body shorter than Content-Length is incomplete, not a message.
    fx("cl_short_rejects", show.t2(Http.parse("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nhi")), show.t2(None{}))
    fx("chunk_hello", show.t6(Http.chunk.decode("5\r\nhello\r\n0\r\n\r\n")), show.t6(Some{"hello"}))
    fx("chunk_many", show.t6(Http.chunk.decode("5\r\nhello\r\n1\r\n \r\n5\r\nworld\r\n0\r\n\r\n")), show.t6(Some{"hello world"}))
    # chunk-size is case-insensitive hex.
    fx("chunk_hex_case", show.t6(Http.chunk.decode("a\r\n0123456789\r\nA\r\n0123456789\r\n0\r\n\r\n")), show.t6(Some{"01234567890123456789"}))
    # RFC 9112 §7.1.1: unknown chunk extensions are ignored.
    fx("chunk_ext_ignored", show.t6(Http.chunk.decode("5;name=\"v\"\r\nhello\r\n0;x\r\n\r\n")), show.t6(Some{"hello"}))
    # RFC 9112 §7.1.2: trailer fields end with an empty line.
    fx("chunk_trailer", show.t6(Http.chunk.decode("2\r\nok\r\n0\r\nExpires: never\r\n\r\n")), show.t6(Some{"ok"}))
    fx("chunk_short_rejects", show.t6(Http.chunk.decode("5\r\nhi\r\n0\r\n\r\n")), show.t6(None{}))
    fx("chunk_no_crlf_after_data_rejects", show.t6(Http.chunk.decode("2\r\nokXX0\r\n\r\n")), show.t6(None{}))
    fx("chunk_unterminated_rejects", show.t6(Http.chunk.decode("2\r\nok\r\n0\r\n")), show.t6(None{}))
    fx("chunk_bare_lf_rejects", show.t6(Http.chunk.decode("2\nok\r\n0\r\n\r\n")), show.t6(None{}))
    # A size that overflows 32 bits must not wrap to a small length (smuggling).
    fx("chunk_overflow_rejects", show.t6(Http.chunk.decode("100000002\r\nok\r\n0\r\n\r\n")), show.t6(None{}))
    # RFC 9112 §6.1: chunked request without Content-Length is framed by chunks.
    fx("parse_chunked_req", show.t1(Http.got_body(Http.parse("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n3\r\n yo\r\n0\r\n\r\n"))), show.t1(Bytes.from_string("hi yo")))
    # Header block not finished: read on while open; a cut after close is not a message.
    fx("frame_head_more", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-", False{}, False{})), show.t7(Http.FrameMore{}))
    fx("frame_head_cut_bad", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-", True{}, False{})), show.t7(Http.FrameBad{}))
    # A non-octet can carry into the preceding byte of a rolling delimiter.
    fx("frame_false_blank", show.t7(Http.frame("HTTP/1.1 204 No Content\r\n" ++ SCon{Chr{12}, SCon{Chr{266}, SNil{}}}, False{}, False{})), show.t7(Http.FrameMore{}))
    # RFC 9112 §6.3 (6) and §8: short Content-Length body.
    fx("frame_cl_more", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhi", False{}, False{})), show.t7(Http.FrameMore{}))
    fx("frame_cl_cut_bad", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhi", True{}, False{})), show.t7(Http.FrameBad{}))
    # Chunked: a partial chunk reads on; the last-chunk ends it without close.
    fx("frame_chunked_more", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhel", False{}, False{})), show.t7(Http.FrameMore{}))
    fx("frame_chunked_done", show.t9(body_of(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n", False{}, False{}))), show.t9(Some{Bytes.from_string("hello")}))
    # RFC 9112 §6.3 (1): 204 and 304 have no body.
    fx("frame_204", show.t9(body_of(Http.frame("HTTP/1.1 204 No Content\r\n\r\n", False{}, False{}))), show.t9(Some{Bytes.from_string("")}))
    fx("frame_304", show.t9(body_of(Http.frame("HTTP/1.1 304 Not Modified\r\nContent-Length: 9\r\n\r\n", False{}, False{}))), show.t9(Some{Bytes.from_string("")}))
    fx("frame_bad_status", show.t7(Http.frame("HTTP/1.1 abc OK\r\n\r\n", False{}, False{})), show.t7(Http.FrameBad{}))
    # A bad chunk is never a message, even while the connection is open.
    fx("frame_chunk_bad_size", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nG\r\n", False{}, False{})), show.t7(Http.FrameBad{}))
    fx("frame_chunk_bad_data", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nokXX", False{}, False{})), show.t7(Http.FrameBad{}))
    fx("frame_chunk_bare_lf", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\n", False{}, False{})), show.t7(Http.FrameBad{}))
    # A size line that has not ended can still become a chunk.
    fx("frame_chunk_size_more", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5", False{}, False{})), show.t7(Http.FrameMore{}))
    # RFC 9112 §6.3: both Content-Length and Transfer-Encoding is an error.
    fx("frame_cl_and_te", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\nZ", False{}, False{})), show.t7(Http.FrameBad{}))
    fx("frame_bad_length", show.t7(Http.frame("HTTP/1.1 200 OK\r\nContent-Length: 5abc\r\n\r\n", False{}, False{})), show.t7(Http.FrameBad{}))
    # RFC 9112 §6.3: a transfer coding other than chunked is read until close.
    fx("frame_te_gzip_more", show.t7(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabc", False{}, False{})), show.t7(Http.FrameMore{}))
    fx("frame_te_gzip_close", show.t9(body_of(Http.frame("HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nabc", True{}, False{}))), show.t9(Some{Bytes.from_string("abc")}))
    fx("text_utf8", Http.text(Http.Res{200, Http.empty(), Bytes.from_string(SCon{Chr{195}, SCon{Chr{169}, SNil{}}})}), "é")
    fx("json_flag", show.t10(Http.json(Http.Res{200, Http.empty(), Bytes.from_string("true")})), show.t10(Some{Json.Flag{True{}}}))
    fx("json_utf8", show.t10(Http.json(Http.Res{200, Http.empty(), Bytes.from_string("\"\u{c3}\u{a9}\"")})), show.t10(Some{Json.Str{Json.utf8("é")}}))
    fx("json_bad_utf8_none", show.t10(Http.json(Http.Res{200, Http.empty(), Bytes.from_string("\"\u{c3}\"")})), show.t10(None{}))
    # RFC 9110 §15.2: 100 and 103 are not the final response.
    fx("frame_100_waits", show.t7(Http.frame("HTTP/1.1 100 Continue\r\n\r\n", False{}, False{})), show.t7(Http.FrameMore{}))
    fx("frame_100_cut", show.t7(Http.frame("HTTP/1.1 100 Continue\r\n\r\n", True{}, False{})), show.t7(Http.FrameBad{}))
    fx("frame_100_then_ok", show.t9(body_of(Http.frame("HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", False{}, False{}))), show.t9(Some{Bytes.from_string("ok")}))
    fx("frame_103_then_ok", show.t9(body_of(Http.frame("HTTP/1.1 103 Early Hints\r\nLink: </a>; rel=preload\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok", False{}, False{}))), show.t9(Some{Bytes.from_string("ok")}))
    # 101 switches the protocol; nothing follows.
    fx("frame_101_final", show.t9(body_of(Http.frame("HTTP/1.1 101 Switching Protocols\r\n\r\n", False{}, False{}))), show.t9(Some{Bytes.from_string("")}))
    fx("frame_interim_cap", show.t7(Http.frame(hints(9n), False{}, False{})), show.t7(Http.FrameBad{}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("frame_interim_eight", show.t9(body_of(Http.frame(hints(8n) ++ "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nZ", False{}, False{}))), show.t9(Some{Bytes.from_string("Z")}))
    # Content-Length counts octets; caller CL/TE never reach the wire; field values cannot inject lines.
    fx("req_post_guarded", show.t1(Http.encode_req("POST", "/", "h:8080", Http.set(Http.set(Http.set(Http.empty(), "Content-Length", "99"), "Transfer-Encoding", "chunked"), "X-A", "1\r\nEvil: 1"), Bytes.from_string(SCon{Chr{195}, SCon{Chr{169}, SNil{}}}))), show.t1(Bytes.from_string("POST / HTTP/1.1\r\nhost: h:8080\r\nconnection: close\r\nx-a: 1Evil: 1\r\ncontent-length: 2\r\n\r\n" ++ SCon{Chr{195}, SCon{Chr{169}, SNil{}}})))
    # RFC 9110 §15.4.2 note: user agents change POST to GET on 301 and 302; body headers go with the body.
    fx("redirect_301_post_to_get", show.t13(Http.redirect(301, Http.set(Http.empty(), "location", "z"), Http.Hop{"POST", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")})), show.t13(Some{Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/z"}, Http.set(Http.empty(), "x-a", "1"), Bytes.new(0)}}))
    fx("redirect_302_get_kept", show.t13(Http.redirect(302, Http.set(Http.empty(), "location", "/q?1"), Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.empty(), "x-a", "1"), Bytes.new(0)})), show.t13(Some{Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/q?1"}, Http.set(Http.empty(), "x-a", "1"), Bytes.new(0)}}))
    # §15.4.4: 303 means GET the new URI.
    fx("redirect_303_put_to_get", show.t13(Http.redirect(303, Http.set(Http.empty(), "location", "/done"), Http.Hop{"PUT", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")})), show.t13(Some{Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/done"}, Http.set(Http.empty(), "x-a", "1"), Bytes.new(0)}}))
    fx("redirect_303_head_kept", show.t13(Http.redirect(303, Http.set(Http.empty(), "location", "/done"), Http.Hop{"HEAD", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.empty(), Bytes.new(0)})), show.t13(Some{Http.Hop{"HEAD", Url.Abs{"https", "a.com", 443, "/done"}, Http.empty(), Bytes.new(0)}}))
    # §15.4.8, §15.4.9: 307 and 308 keep the method and the body.
    fx("redirect_307_keeps_post", show.t13(Http.redirect(307, Http.set(Http.empty(), "location", "/v2"), Http.Hop{"POST", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")})), show.t13(Some{Http.Hop{"POST", Url.Abs{"https", "a.com", 443, "/v2"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")}}))
    fx("redirect_308_keeps_put", show.t13(Http.redirect(308, Http.set(Http.empty(), "location", "/v2"), Http.Hop{"PUT", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")})), show.t13(Some{Http.Hop{"PUT", Url.Abs{"https", "a.com", 443, "/v2"}, Http.set(Http.set(Http.empty(), "content-type", "text/plain"), "x-a", "1"), Bytes.from_string("b")}}))
    fx("redirect_same_origin_keeps_creds", show.t13(Http.redirect(302, Http.set(Http.empty(), "location", "/b"), Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.set(Http.empty(), "authorization", "t"), Bytes.new(0)})), show.t13(Some{Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/b"}, Http.set(Http.empty(), "authorization", "t"), Bytes.new(0)}}))
    fx("redirect_200_none", show.t13(Http.redirect(200, Http.set(Http.empty(), "location", "/z"), Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.empty(), Bytes.new(0)})), show.t13(None{}))
    fx("redirect_no_location_none", show.t13(Http.redirect(301, Http.empty(), Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.empty(), Bytes.new(0)})), show.t13(None{}))
    fx("redirect_other_scheme_none", show.t13(Http.redirect(301, Http.set(Http.empty(), "location", "ftp://a.com/"), Http.Hop{"GET", Url.Abs{"https", "a.com", 443, "/x/y"}, Http.empty(), Bytes.new(0)})), show.t13(None{}))
    fx("after_cl", show.t6(Http.after("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokNEXT", False{})), show.t6(Some{"NEXT"}))
    fx("after_chunk", show.t6(Http.after("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\nNEXT", False{})), show.t6(Some{"NEXT"}))
    fx("after_close_none", show.t6(Http.after("HTTP/1.1 200 OK\r\n\r\nhello", False{})), show.t6(None{}))
    fx("after_204", show.t6(Http.after("HTTP/1.1 204 No Content\r\n\r\nNEXT", False{})), show.t6(Some{"NEXT"}))
    # Repeated Set-Cookie lines stay separate, in order. header() is the first, never a join.
    fx("set_cookie_kept", show.t5(Http.res_fields(Http.parse_res("HTTP/1.1 200 OK\r\nSet-Cookie: a=1\r\nSet-Cookie: b=2\r\n\r\n"), "set-cookie")), show.t5(["a=1", "b=2"]))
    fx("set_cookie_not_joined", Http.header(Http.add(Http.add(Http.empty(), "set-cookie", "a=1"), "set-cookie", "b=2"), "set-cookie"), "a=1")
    # RFC 9110 §5.3: a repeated list field keeps every value.
    fx("vary_kept", show.t5(Http.res_fields(Http.parse_res("HTTP/1.1 200 OK\r\nVary: accept\r\nVary: accept-encoding\r\n\r\n"), "vary")), show.t5(["accept", "accept-encoding"]))
    # serve reads on while the header block is open.
    fx("req_head_more", show.t16(Http.parse.got("GET / HTTP/1.1\r\nHost: x\r\n")), show.t16(Http.GotMore{}))
    # RFC 9112 §6.3 (6): a body shorter than Content-Length is read on, not refused.
    fx("req_cl_more", show.t16(Http.parse.got("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nhi")), show.t16(Http.GotHead{Http.Req{"POST", "/", Http.add(Http.add(Http.empty(), "host", "x"), "content-length", "5"), Bytes.new(0)}}))
    # RFC 9112 §7.1: an open chunked body is read on.
    fx("req_chunk_more", show.t16(Http.parse.got("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi")), show.t16(Http.GotHead{Http.Req{"POST", "/", Http.add(Http.add(Http.empty(), "host", "x"), "transfer-encoding", "chunked"), Bytes.new(0)}}))
    # A bad chunk size is refused at once, not waited on.
    fx("req_chunk_bad", show.t16(Http.parse.got("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n")), show.t16(Http.GotBad{}))
    # RFC 9112 §6.3 (4): a request coding other than chunked is refused.
    fx("req_te_other_bad", show.t16(Http.parse.got("POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: gzip\r\n\r\n")), show.t16(Http.GotBad{}))
    # Only HTTP/1.1 and HTTP/1.0 request lines are messages.
    fx("req_http2_bad", show.t16(Http.parse.got("GET / HTTP/2.0\r\nHost: x\r\n\r\n")), show.t16(Http.GotBad{}))
    # RFC 9112 §3.2: HTTP/1.0 does not need Host.
    fx("req_http10_no_host", show.t1(Http.got_body(Http.parse("POST / HTTP/1.0\r\nContent-Length: 2\r\n\r\nhi"))), show.t1(Bytes.from_string("hi")))
    # RFC 9110 §8.6: 204 has no body and no Content-Length.
    fx("encode_204_nobody", show.t1(Http.encode(Http.Res{204, Http.empty(), Bytes.from_string("x")})), show.t1(Bytes.from_string("HTTP/1.1 204 No Content\r\n\r\n")))
    # RFC 9110 §9.3.2: HEAD gets the length but not the body.
    fx("encode_head", show.t1(Http.encode.on(Http.Res{200, Http.empty(), Bytes.from_string("hi")}, True{})), show.t1(Bytes.from_string("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\n")))
    fx("encode_filtered_fields", show.t1(Http.encode(Http.Res{200, Http.add(Http.empty(), "X-\rA", "ab\ncd"), Bytes.from_string("xyz")})), show.t1(Bytes.from_string("HTTP/1.1 200 OK\r\nX-A: abcd\r\ncontent-length: 3\r\n\r\nxyz")))
    # A complete Content-Length request leaves the next request untouched.
    fx("req_after_content_length", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 2\r\n\r\nhiGET / HTTP/1.1\r\nHost: x\r\n\r\n"])), show.t17(Some{("hi", "GET / HTTP/1.1\r\nHost: x\r\n\r\n")}))
    # A complete chunked request leaves the next request untouched.
    fx("req_after_chunked", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhi\r\n0\r\n\r\nGET / HTTP/1.1\r\nHost: x\r\n\r\n"])), show.t17(Some{("hi", "GET / HTTP/1.1\r\nHost: x\r\n\r\n")}))
    # A request with no body is whole at the blank line.
    fx("req_hint_complete", show.t17(Http.serve.frame(["GET / HTTP/1.1\r\nHost: x\r\n\r\n"])), show.t17(Some{("", "")}))
    # A chunked body fed in two pieces decodes as if it came at once.
    fx("chunk_feed_split", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhel", "lo\r\n0\r\n\r\n"])), show.t17(Some{("hello", "")}))
    # A split inside the size line or the final CRLF CRLF still decodes.
    fx("chunk_feed_split_size", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n3", "\r\nabc\r\n0\r\n\r", "\n"])), show.t17(Some{("abc", "")}))
    # Bytes after the last chunk and trailer belong to the next request.
    fx("chunk_suffix_pipelined", show.t6(Http.chunk.suffix("1\r\na\r\n0\r\nT: 1\r\n\r\nGET")), show.t6(Some{"GET"}))
    # RFC 9110 §8.4.1.3: a gzip body is decoded; the headers stay as sent.
    fx("decoded_gzip", show.t1(Http.res_body(Http.decoded.some(Http.Res{200, Http.set(Http.empty(), "content-encoding", "gzip"), Bytes.from_string(gzbytes([31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 203, 72, 205, 201, 201, 87, 72, 175, 202, 44, 80, 40, 207, 47, 202, 73, 1, 0, 107, 125, 232, 183, 16, 0, 0, 0]))}))), show.t1(Bytes.from_string("hello gzip world")))
    # RFC 9110 §8.4: codings are listed in the order applied, so they are undone in reverse.
    fx("decoded_order", show.t1(Http.res_body(Http.decoded.some(Http.Res{200, Http.set(Http.empty(), "content-encoding", "deflate, gzip"), Bytes.from_string(gzbytes([31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 171, 152, 163, 173, 121, 62, 252, 132, 231, 26, 31, 93, 45, 54, 6, 209, 15, 44, 220, 0, 65, 130, 38, 92, 18, 0, 0, 0]))}))), show.t1(Bytes.from_string("two layers")))
    # A coding we cannot decode leaves the body as sent.
    fx("decoded_unknown", show.t1(Http.res_body(Http.decoded.some(Http.Res{200, Http.set(Http.empty(), "content-encoding", "br"), Bytes.from_string("xyz")}))), show.t1(Bytes.from_string("xyz")))
    # A corrupt gzip body is a malformed response.
    fx("decoded_corrupt", show.t19(Http.decoded(Http.Res{200, Http.set(Http.empty(), "content-encoding", "gzip"), Bytes.from_string("not gzip")})), show.t19(Fail{Http.ErrBad{}}))
    # An empty body (HEAD, 204, 304) is never decoded.
    fx("decoded_empty", show.t1(Http.res_body(Http.decoded.some(Http.Res{200, Http.set(Http.empty(), "content-encoding", "gzip"), Bytes.from_string("")}))), show.t1(Bytes.from_string("")))
    # fetch asks for the codings it can undo unless the caller says otherwise.
    fx("accept_enc_default", Http.header(Http.accept.enc(Http.empty(), "gzip, deflate, br"), "accept-encoding"), "gzip, deflate, br")

def run.part2() -> IO(Unit):
  do IO<Unit>:
    # A caller's own Accept-Encoding wins.
    fx("accept_enc_caller", Http.header(Http.accept.enc(Http.set(Http.empty(), "accept-encoding", "identity"), "gzip, deflate"), "accept-encoding"), "identity")
    # RFC 9112 §7.1: a chunked request may carry multiple data chunks.
    fx("serve_chunk_run", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\na\r\n0123456789\r\n1\r\n!\r\n0\r\n\r\n"])), show.t17(Some{("0123456789!", "")}))
    # RFC 9112 §8: a request cut short is not a request.
    fx("serve_cl_short", show.t17(Http.serve.frame(["POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 5\r\n\r\nhell"])), show.t17(None{}))
    fx("loop_cookies_whole", show.t7(Http.res.frame(["HTTP/1.1 200 OK\r\nSet-Cookie: a=1\r\nSet-Cookie: b=2\r\nContent-Length: 0\r\n\r\n"], False{}, False{})), show.t7(Http.frame("HTTP/1.1 200 OK\r\nSet-Cookie: a=1\r\nSet-Cookie: b=2\r\nContent-Length: 0\r\n\r\n", False{}, False{})))
    # RFC 9112 §6.3 (8): a body that ends at close leaves nothing to reuse the connection for.
    fx("loop_close_rest", show.t9(Http.rt.rest(Http.rv.go(["HTTP/1.1 200 OK\r\n\r\nabc"], True{}, False{}, Http.RtMore{Http.rv.start()}))), show.t9(None{}))
    # A self-delimited body leaves the bytes that came with its end, and no later read is taken.
    fx("loop_cl_rest", show.t9(Http.rt.rest(Http.rv.go(["HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\no", "kNE", "XT"], False{}, False{}, Http.RtMore{Http.rv.start()}))), show.t9(Some{Bytes.from_string("NE")}))
    # A Content-Length body stops at its length; bytes past it are not body.
    fx("stream_len_split", show.t21(Http.pc.of(Http.RbLen{3}, Bytes.from_string("abcdef"))), show.t21(Http.Pc{Http.RbDone{}, Http.PoPiece{Bytes.from_string("abc")}}))
    # A short read is a piece, and the rest is still owed.
    fx("stream_len_more", show.t21(Http.pc.of(Http.RbLen{5}, Bytes.from_string("ab"))), show.t21(Http.Pc{Http.RbLen{3}, Http.PoPiece{Bytes.from_string("ab")}}))
    # A chunk split across reads gives the bytes that have arrived.
    fx("stream_chunk_piece", show.t21(Http.pc.of(Http.RbChunk{Http.dc.start()}, Bytes.from_string("5\r\nhel"))), show.t21(Http.Pc{Http.RbChunk{Http.DcData{2}}, Http.PoPiece{Bytes.from_string("hel")}}))
    # The last chunk ends the stream even when no data came with it.
    fx("stream_chunk_end", show.t21(Http.pc.of(Http.RbChunk{Http.dc.start()}, Bytes.from_string("0\r\n\r\n"))), show.t21(Http.Pc{Http.RbDone{}, Http.PoEnd{}}))
    # RFC 9112 §8: a close before Content-Length is met is an error.
    fx("stream_len_cut", show.t21(Http.pc.eof(Http.RbLen{3})), show.t21(Http.Pc{Http.RbDone{}, Http.PoBad{Http.ErrBad{}}}))
    # A body with no Content-Encoding passes through as sent.
    fx("decoded_plain", show.t19(Http.decoded(Http.Res{200, Http.empty(), Bytes.from_string("hi")})), show.t19(Done{Http.Res{200, Http.empty(), Bytes.from_string("hi")}}))
    # LAW: a refused connect is retried, and the error is kept for when retries run out.
    fx("retry_connect", show.t25(Http.retry.judge(True{}, Fail{Http.ErrConnect{61, "refused"}})), show.t25((Fail{Http.ErrConnect{61, "refused"}}, Some{""})))
    # LAW: a timeout is retried.
    fx("retry_timeout", show.t25(Http.retry.judge(True{}, Fail{Http.ErrTimeout{}})), show.t25((Fail{Http.ErrTimeout{}}, Some{""})))
    # LAW: other errors would repeat, so they end the retries.
    fx("retry_dns_stops", show.t25(Http.retry.judge(True{}, Fail{Http.ErrDns{}})), show.t25((Fail{Http.ErrDns{}}, None{})))
    # LAW: a 503 is retried with its Retry-After, and the response is kept whole.
    fx("retry_503", show.t25(Http.retry.judge(True{}, Done{Http.Res{503, Http.set(Http.empty(), "retry-after", "2"), Bytes.from_string("busy")}})), show.t25((Done{Http.Res{503, Http.set(Http.empty(), "retry-after", "2"), Bytes.from_string("busy")}}, Some{"2"})))
    # LAW: a retryable status without Retry-After asks for the backoff ("").
    fx("retry_429_backoff", show.t25(Http.retry.judge(True{}, Done{Http.Res{429, Http.empty(), Bytes.from_string("")}})), show.t25((Done{Http.Res{429, Http.empty(), Bytes.from_string("")}}, Some{""})))
    # LAW: a success ends the retries.
    fx("retry_200_stops", show.t25(Http.retry.judge(True{}, Done{Http.Res{200, Http.empty(), Bytes.from_string("ok")}})), show.t25((Done{Http.Res{200, Http.empty(), Bytes.from_string("ok")}}, None{})))
    # LAW: POST is not retried, not even on a 503 or a refused connect.
    fx("retry_post_stops", show.t25(Http.retry.judge(Http.pool.idempotent("POST"), Done{Http.Res{503, Http.empty(), Bytes.from_string("busy")}})), show.t25((Done{Http.Res{503, Http.empty(), Bytes.from_string("busy")}}, None{})))
    fx("retry_post_connect_stops", show.t25(Http.retry.judge(Http.pool.idempotent("POST"), Fail{Http.ErrConnect{61, "refused"}})), show.t25((Fail{Http.ErrConnect{61, "refused"}}, None{})))
    # LAW: for fixed jitter r, the wait is half the base plus r mod (half + 1).
    fx("retry_backoff", show.t26([Http.retry.backoff(0n, 0), Http.retry.backoff(0n, 4294967295), Http.retry.backoff(1n, 0), Http.retry.backoff(1n, 1000), Http.retry.backoff(3n, 7), Http.retry.backoff(6n, 0), Http.retry.backoff(10n, 4294967295)]), show.t26([250, 372, 500, 999, 2007, 15000, 15983]))
    # LAW: Retry-After in seconds is a wait in ms, at most 30 s.
    fx("retry_after_secs", show.t27([Http.retry.after("0", retry_now()), Http.retry.after("2", retry_now()), Http.retry.after("120", retry_now()), Http.retry.after("99999999999", retry_now())]), show.t27([Some{0}, Some{2000}, Some{30000}, Some{30000}]))
    # LAW: Retry-After as an HTTP-date waits until then; a past date waits 0.
    fx("retry_after_date", show.t27([Http.retry.after("Sun, 06 Nov 1994 08:49:37 GMT", retry_now()), Http.retry.after("Sun, 06 Nov 1994 08:49:37 GMT", Time.Instant.of_unix(Int.I64.from_u32(784111800)))]), show.t27([Some{2000}, Some{0}]))
    # LAW: an absent or unreadable Retry-After is no delay.
    fx("retry_after_bad", show.t27([Http.retry.after("", retry_now()), Http.retry.after("soon", retry_now()), Http.retry.after("-1", retry_now())]), show.t27([None{}, None{}, None{}]))
    # LAW: Retry-After wins over the backoff; without it, the backoff.
    fx("retry_delay", show.t26([Http.retry.delay("3", retry_now(), 1n, 0), Http.retry.delay("", retry_now(), 1n, 0), Http.retry.delay("soon", retry_now(), 2n, 5)]), show.t26([3000, 500, 1005]))
    fx("proxy_no_exact", Bool.show(Http.proxy.no_match("example.com", 80, "example.com")), Bool.show(True{}))
    fx("proxy_no_subdomain", Bool.show(Http.proxy.no_match("api.example.com", 443, ".example.com")), Bool.show(True{}))
    fx("proxy_no_boundary", Bool.show(Http.proxy.no_match("notexample.com", 80, "example.com")), Bool.show(False{}))
    fx("proxy_no_port", Bool.show(Http.proxy.no_match("example.com", 80, "example.com:443")), Bool.show(False{}))
    fx("proxy_no_list", Bool.show(Http.proxy.no_match("api.example.com", 443, " localhost , .example.com:443 ")), Bool.show(True{}))
    fx("proxy_no_wildcard", Bool.show(Http.proxy.no_match("example.com", 443, "*")), Bool.show(True{}))
    fx("proxy_no_ipv6", Bool.show(Http.proxy.no_match("::1", 443, "[::1]:443")), Bool.show(True{}))
    fx("proxy_absolute_request", show.t1(Http.encode_req("GET", Http.proxy.absolute("http", "example.com:8080", "/x?q=1"), "example.com:8080", Http.empty(), Bytes.new(0))), show.t1(Bytes.from_string("GET http://example.com:8080/x?q=1 HTTP/1.1\r\nhost: example.com:8080\r\nconnection: close\r\n\r\n")))
    # LAW: §5.1.3: a host domain-matches itself and a parent domain on a label boundary; an IP address matches only itself.
    fx("cookie_domain_match", show.t29([Http.cookie.domain_match("www.site.example", "site.example"), Http.cookie.domain_match("site.example", "site.example"), Http.cookie.domain_match("badsite.example", "site.example"), Http.cookie.domain_match("site.example", "www.site.example"), Http.cookie.domain_match("10.0.0.1", "0.0.1"), Http.cookie.domain_match("10.0.0.1", "10.0.0.1")]), show.t29([True{}, True{}, False{}, False{}, False{}, True{}]))
    # LAW: §5.7: no Domain is host-only; Domain widens to subdomains, never to another site or a public suffix; ports do not matter.
    fx("cookie_domain_scope", show.t5([cookie_sent("https://www.site.example/", ["a=1"], 0, "https://www.site.example/x"), cookie_sent("https://www.site.example/", ["a=1"], 0, "https://sub.www.site.example/"), cookie_sent("https://www.site.example/", ["b=2; Domain=.Site.Example"], 0, "https://other.site.example/"), cookie_sent("https://www.site.example/", ["f=6; Domain=www.site.example"], 0, "https://x.www.site.example/"), cookie_sent("https://www.site.example/", ["c=3; Domain=evil.example"], 0, "https://evil.example/"), cookie_sent("https://www.site.example/", ["d=4; Domain=example"], 0, "https://other.example/"), cookie_sent("https://a.example/", ["e=5"], 0, "https://b.example/"), cookie_sent("https://a.example/", ["g=7"], 0, "http://a.example:8080/")]), show.t5(["a=1", "", "b=2", "f=6", "", "", "", "g=7"]))
    # LAW: §5.1.4: a cookie path matches itself and the paths under it at a "/".
    fx("cookie_path_match", show.t29([Http.cookie.path_match("/docs", "/docs"), Http.cookie.path_match("/docs/web", "/docs"), Http.cookie.path_match("/docsets", "/docs"), Http.cookie.path_match("/docs/x", "/docs/"), Http.cookie.path_match("/docs", "/docs/"), Http.cookie.path_match("/", "/docs")]), show.t29([True{}, True{}, False{}, True{}, False{}, False{}]))
    # LAW: §5.1.4: the default path is the request path up to its last "/", or "/".
    fx("cookie_default_path", show.t5([Http.cookie.default_path("/docs/web/page"), Http.cookie.default_path("/page"), Http.cookie.default_path(""), Http.cookie.default_path("/docs/"), Http.cookie.default_path("docs")]), show.t5(["/docs/web", "/", "/", "/docs", "/"]))
    # LAW: §5.7, §5.8.3: the default or given path scopes a cookie, the query is not path, an invalid Path is the default, and longer paths go first.
    fx("cookie_path_scope", show.t5([cookie_sent("https://s.example/docs/login", ["a=1"], 0, "https://s.example/docs/x"), cookie_sent("https://s.example/docs/login", ["a=1"], 0, "https://s.example/other"), cookie_sent("https://s.example/docs/login", ["a=1"], 0, "https://s.example/docs?q=1"), cookie_sent("https://s.example/docs/login", ["z=1; Path=nope"], 0, "https://s.example/other"), cookie_sent("https://s.example/", ["x=1; Path=/", "y=2; Path=/docs"], 0, "https://s.example/docs/page")]), show.t5(["a=1", "", "a=1", "", "y=2; x=1"]))
    # LAW: §5.1.1: cookie-dates in the common forms, and ones that are not dates.
    fx("cookie_date", show.t27([cookie_unix(Http.cookie.date("Sun, 06 Nov 1994 08:49:37 GMT")), cookie_unix(Http.cookie.date("Sunday, 06-Nov-94 08:49:37 GMT")), cookie_unix(Http.cookie.date("Sun Nov  6 08:49:37 1994")), cookie_unix(Http.cookie.date("Thu, 01-Jan-1970 00:00:01 GMT")), cookie_unix(Http.cookie.date("06 Nov 1994")), cookie_unix(Http.cookie.date("Sun, 31 Feb 1994 08:49:37 GMT")), cookie_unix(Http.cookie.date("Sun, 06 Nov 1600 08:49:37 GMT")), cookie_unix(Http.cookie.date("Sun, 06 Nov 1994 24:00:00 GMT"))]), show.t27([Some{784111777}, Some{784111777}, Some{784111777}, Some{1}, None{}, None{}, None{}, None{}]))
    # LAW: §5.6.1, §5.6.2, §5.7: Max-Age beats Expires either way round, a cookie dies at its expiry, a past expiry deletes the cookie of the same path, session cookies last, leading zeros do not lengthen Max-Age, and no cookie outlives 400 days.
    fx("cookie_expiry", show.t5([cookie_after(["a=1; Max-Age=60"], 59), cookie_after(["a=1; Max-Age=60"], 60), cookie_after(["b=1; Expires=Thu, 01 Jan 1970 00:00:00 GMT; Max-Age=60"], 0), cookie_after(["b=1; Max-Age=0; Expires=Wed, 06 Nov 1996 08:49:37 GMT"], 0), cookie_after(["c=1; Expires=Sun, 06 Nov 1994 08:49:36 GMT"], 0), cookie_after(["d=1; Expires=Sun, 06 Nov 1994 08:50:37 GMT"], 59), cookie_after(["d=1; Expires=Sun, 06 Nov 1994 08:50:37 GMT"], 60), cookie_after(["e=1", "e=; Max-Age=0"], 0), cookie_after(["e=1; Path=/", "e=; Max-Age=0; Path=/x"], 0), cookie_after(["f=1", "f=2"], 0), cookie_after(["g=1"], 315360000), cookie_after(["h=1; Max-Age=soon"], 315360000), cookie_after(["i=1; Max-Age=99999999999"], 34559999), cookie_after(["i=1; Max-Age=99999999999"], 34560000), cookie_after(["j=1; Expires=Wed, 06 Nov 2030 08:49:37 GMT"], 34560000), cookie_after(["k=1", "k=; Max-Age=0000000000"], 0), cookie_after(["l=1; Max-Age=00000000060"], 59), cookie_after(["l=1; Max-Age=00000000060"], 60)]), show.t5(["a=1", "", "b=1", "", "", "d=1", "", "", "e=1", "f=2", "g=1", "h=1", "i=1", "", "", "", "l=1", ""]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    run.part2()
    IO.print("PASS 120 fixtures")
