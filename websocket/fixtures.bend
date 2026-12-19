# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./pure.bend as WS

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def of(+s: String) -> Bytes.Bytes:
  Bytes.from_string(s)

def octets(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{h, t}:
      SCon{Chr{h}, octets(t)}

def unhex(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

# RFC 6455 §5.7: "Hello" masked with 37 fa 21 3d.
def masked_hello() -> Bytes.Bytes:
  of(octets([129, 133, 55, 250, 33, 61, 127, 159, 77, 81, 88]))

# The octets of a cursor not decoded yet.
def left(c: Bytes.Cursor) -> Bytes.Bytes:
  Bytes.Cursor{b, +pos, start, +end} = c
  Bytes.snd(Bytes.slice(b, pos, (end - pos : U32)))

# WS.parse on b, with each cursor shown as the octets it has left.
def parse.seen(d: WS.Decode<Bytes.Bytes, Bytes.Cursor>) -> WS.Decode<Bytes.Bytes, Bytes.Bytes>:
  match d:
    case WS.Need{c}:
      WS.Need{left(c)}
    case WS.Got{f, c}:
      WS.Got{f, left(c)}
    case WS.Bad{code, why}:
      WS.Bad{code, why}

def parse(+masked: Bool, +max: U32, b: Bytes.Bytes) -> WS.Decode<Bytes.Bytes, Bytes.Bytes>:
  parse.seen(WS.parse(masked, max, Bytes.Cursor.new(b)))

def reply(+extra: String) -> String:
  "HTTP/1.1 101 Switching Protocols\r\nUpgrade: WebSocket\r\nConnection: keep-alive, Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=" ++ extra

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.unit(u: Unit) -> String:
  "()"

def show.t2(p: U32 & String) -> String:
  (a, b) = p
  "(" ++ U32.show(a) ++ ", " ++ show.str(b) ++ ")"

def show.t3(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t1(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t3(v) ++ "}"

def show.t4(r: Result<&1, &1, U32 & String, Unit>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.unit(v) ++ "}"

def show.t5(v: WS.Split) -> String:
  match v:
    case WS.Found{x0, x1}:
      "Found{" ++ show.str(x0) ++ ", " ++ show.t3(x1) ++ "}"
    case WS.Short{x0}:
      "Short{" ++ show.t3(x0) ++ "}"
    case WS.Long{}:
      "Long"

def show.t7(v: WS.Frame<Bytes.Bytes>) -> String:
  match v:
    case WS.Frame{x0, x1, x2}:
      "Frame{" ++ Bool.show(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ show.t3(x2) ++ "}"

def show.t6(v: WS.Decode<Bytes.Bytes, Bytes.Bytes>) -> String:
  match v:
    case WS.Need{x0}:
      "Need{" ++ show.t3(x0) ++ "}"
    case WS.Got{x0, x1}:
      "Got{" ++ show.t7(x0) ++ ", " ++ show.t3(x1) ++ "}"
    case WS.Bad{x0, x1}:
      "Bad{" ++ U32.show(x0) ++ ", " ++ show.str(x1) ++ "}"

def show.t10(v: WS.Partial) -> String:
  match v:
    case WS.Idle{}:
      "Idle"
    case WS.Open{x0, x1}:
      "Open{" ++ U32.show(x0) ++ ", " ++ show.t3(x1) ++ "}"

def show.t11(v: WS.Msg) -> String:
  match v:
    case WS.Message{x0, x1}:
      "Message{" ++ U32.show(x0) ++ ", " ++ show.t3(x1) ++ "}"
    case WS.Control{x0, x1}:
      "Control{" ++ U32.show(x0) ++ ", " ++ show.t3(x1) ++ "}"
    case WS.More{}:
      "More"

def show.t9(p: WS.Partial & WS.Msg) -> String:
  (a, b) = p
  "(" ++ show.t10(a) ++ ", " ++ show.t11(b) ++ ")"

def show.t8(r: Result<&1, &1, U32 & String, WS.Partial & WS.Msg>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t9(v) ++ "}"

def show.t13(p: U32 & Bytes.Bytes) -> String:
  (a, b) = p
  "(" ++ U32.show(a) ++ ", " ++ show.t3(b) ++ ")"

def show.t12(r: Result<&1, &1, U32 & String, U32 & Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t2(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t13(v) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 6455 §1.3 and §4.2.2: the sample key, the octets hashed, and the digest's base64.
    fx("accept_rfc_sample", WS.accept.of(unhex(Bytes.from_hex("b37a4f2cc0624f1690f64606cf385945b2bec4ea"))), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")
    fx("key_rfc_sample", WS.key.of(of("the sample nonce")), "dGhlIHNhbXBsZSBub25jZQ==")
    fx("request_rfc", show.t1(WS.request("server.example.com", "/chat", "dGhlIHNhbXBsZSBub25jZQ==")), show.t1(Done{of("GET /chat HTTP/1.1\r\nHost: server.example.com\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n")}))
    # CR or LF in a caller's string would inject headers.
    fx("request_host_crlf", show.t1(WS.request("a.example\r\nX-Evil: 1", "/chat", "dGhlIHNhbXBsZSBub25jZQ==")), show.t1(Fail{(22, "host is not visible ASCII")}))
    fx("request_path_crlf", show.t1(WS.request("a.example", "/chat\r\nX-Evil: 1", "dGhlIHNhbXBsZSBub25jZQ==")), show.t1(Fail{(22, "path is not an origin-form target")}))
    fx("request_path_absolute", show.t1(WS.request("a.example", "http://a.example/chat", "dGhlIHNhbXBsZSBub25jZQ==")), show.t1(Fail{(22, "path is not an origin-form target")}))
    fx("request_key_space", show.t1(WS.request("a.example", "/chat", "a b")), show.t1(Fail{(22, "key is not visible ASCII")}))
    fx("check_accepts", show.t4(WS.check(reply(""), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Done{Unit{}}))
    fx("check_status", show.t4(WS.check("HTTP/1.1 200 OK\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "status line is not HTTP/1.1 101")}))
    fx("check_no_upgrade", show.t4(WS.check("HTTP/1.1 101 Switching Protocols\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "Upgrade is not one websocket")}))
    fx("check_no_connection", show.t4(WS.check("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: keep-alive\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "Connection lacks Upgrade")}))
    fx("check_accept_mismatch", show.t4(WS.check(reply(""), "x3JJHMbDL1EzLkh9GBhXDw==")), show.t4(Fail{(1002, "Sec-WebSocket-Accept is not one match for the key")}))
    fx("check_duplicate_accept", show.t4(WS.check(reply("\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo="), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "Sec-WebSocket-Accept is not one match for the key")}))
    fx("check_duplicate_upgrade", show.t4(WS.check(reply("\r\nUpgrade: websocket"), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "Upgrade is not one websocket")}))
    # Connection is a list header, so its tokens may span lines.
    fx("check_connection_lines", show.t4(WS.check("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: keep-alive\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Done{Unit{}}))
    fx("check_leading_line", show.t4(WS.check("\r\n" ++ reply(""), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "status line is not HTTP/1.1 101")}))
    fx("check_http10", show.t4(WS.check("HTTP/1.0 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "status line is not HTTP/1.1 101")}))
    fx("check_folded_line", show.t4(WS.check(reply("\r\n x-folded: 1"), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "malformed header line")}))
    fx("check_bare_line", show.t4(WS.check(reply("\r\nnot a header"), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "malformed header line")}))
    fx("check_extension", show.t4(WS.check(reply("\r\nSec-WebSocket-Extensions: permessage-deflate"), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "unrequested extension")}))
    fx("check_protocol", show.t4(WS.check(reply("\r\nSec-WebSocket-Protocol: chat"), "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")), show.t4(Fail{(1002, "unrequested subprotocol")}))
    # Frames the server sends right after its head stay as input.
    fx("split_leftover", show.t5(WS.split(of("HTTP/1.1 101 X\r\nA: b\r\n\r\n\u{81}\u{0}"))), show.t5(WS.Found{"HTTP/1.1 101 X\r\nA: b", of("\u{81}\u{0}")}))
    fx("split_short", show.t5(WS.split(of("HTTP/1.1 101 X\r\n"))), show.t5(WS.Short{of("HTTP/1.1 101 X\r\n")}))
    fx("encode_masked_hello", show.t1(WS.encode(WS.Frame{True{}, 1, of("Hello")}, Some{1025636919})), show.t1(Done{masked_hello()}))
    fx("encode_hello", show.t1(WS.encode(WS.Frame{True{}, 1, of("Hello")}, None{})), show.t1(Done{of("\u{81}\u{5}Hello")}))
    fx("encode_256", show.t1(WS.encode(WS.Frame{True{}, 2, Bytes.new(256)}, None{})), show.t1(Done{Bytes.set.u16be(Bytes.set(Bytes.set(Bytes.new(260), 0, 130), 1, 126), 2, 256)}))
    fx("encode_control_long", show.t1(WS.encode(WS.Frame{True{}, 9, Bytes.new(126)}, None{})), show.t1(Fail{(1002, "control frame over 125 bytes")}))
    fx("encode_control_fragment", show.t1(WS.encode(WS.Frame{False{}, 10, Bytes.new(0)}, None{})), show.t1(Fail{(1002, "fragmented control frame")}))
    fx("parse_hello", show.t6(parse(False{}, 1024, of("\u{81}\u{5}Hello"))), show.t6(WS.Got{WS.Frame{True{}, 1, of("Hello")}, Bytes.new(0)}))
    fx("parse_masked_hello", show.t6(parse(True{}, 1024, masked_hello())), show.t6(WS.Got{WS.Frame{True{}, 1, of("Hello")}, Bytes.new(0)}))
    fx("parse_masked_on_client", show.t6(parse(False{}, 1024, masked_hello())), show.t6(WS.Bad{1002, "mask bit does not match the peer's role"}))
    fx("parse_unmasked_on_server", show.t6(parse(True{}, 1024, of("\u{81}\u{5}Hello"))), show.t6(WS.Bad{1002, "mask bit does not match the peer's role"}))
    fx("parse_reserved", show.t6(parse(False{}, 1024, of("\u{c1}\u{0}"))), show.t6(WS.Bad{1002, "reserved bits set"}))
    fx("parse_opcode", show.t6(parse(False{}, 1024, of("\u{83}\u{0}"))), show.t6(WS.Bad{1002, "unknown opcode"}))
    fx("parse_fragmented_ping", show.t6(parse(False{}, 1024, of("\u{9}\u{0}"))), show.t6(WS.Bad{1002, "fragmented control frame"}))
    # The header is judged before its payload arrives.
    fx("parse_long_ping", show.t6(parse(False{}, 1024, of("\u{89}\u{7e}\u{0}\u{7e}"))), show.t6(WS.Bad{1002, "control frame over 125 bytes"}))
    fx("parse_too_big", show.t6(parse(False{}, 4, of("\u{81}\u{5}Hello"))), show.t6(WS.Bad{1009, "frame over the size limit"}))
    # A length of 2^32 or more is over every max, even the largest; its low word is not the length.
    fx("parse_64bit_high_max", show.t6(parse(False{}, 4294967295, of("\u{82}\u{7f}\u{0}\u{0}\u{0}\u{1}\u{0}\u{0}\u{0}\u{0}"))), show.t6(WS.Bad{1009, "frame over the size limit"}))
    fx("feed_fragment_start", show.t8(WS.feed(WS.Idle{}, WS.Frame{False{}, 1, of("Hel")}, 1024)), show.t8(Done{(WS.Open{1, of("Hel")}, WS.More{})}))
    fx("feed_fragment_end", show.t8(WS.feed(WS.Open{1, of("Hel")}, WS.Frame{True{}, 0, of("lo")}, 1024)), show.t8(Done{(WS.Idle{}, WS.Message{1, of("Hello")})}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("feed_control_between", show.t8(WS.feed(WS.Open{1, of("Hel")}, WS.Frame{True{}, 9, of("x")}, 1024)), show.t8(Done{(WS.Open{1, of("Hel")}, WS.Control{9, of("x")})}))
    fx("feed_orphan_continuation", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 0, of("lo")}, 1024)), show.t8(Fail{(1002, "continuation frame without a message")}))
    fx("feed_data_inside_fragments", show.t8(WS.feed(WS.Open{1, of("Hel")}, WS.Frame{True{}, 2, of("x")}, 1024)), show.t8(Fail{(1002, "data frame inside a fragmented message")}))
    fx("feed_utf8", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 1, of(octets([206, 186, 207, 140, 207, 131, 206, 188, 206, 181]))}, 1024)), show.t8(Done{(WS.Idle{}, WS.Message{1, of(octets([206, 186, 207, 140, 207, 131, 206, 188, 206, 181]))})}))
    fx("feed_utf8_four_byte", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 1, of(octets([240, 159, 152, 128]))}, 1024)), show.t8(Done{(WS.Idle{}, WS.Message{1, of(octets([240, 159, 152, 128]))})}))
    fx("feed_overlong", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 1, of(octets([192, 128]))}, 1024)), show.t8(Fail{(1007, "text message is not UTF-8")}))
    fx("feed_truncated", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 1, of(octets([226, 130]))}, 1024)), show.t8(Fail{(1007, "text message is not UTF-8")}))
    fx("feed_surrogate", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 1, of(octets([237, 160, 128]))}, 1024)), show.t8(Fail{(1007, "text message is not UTF-8")}))
    fx("feed_binary_any_octets", show.t8(WS.feed(WS.Idle{}, WS.Frame{True{}, 2, of(octets([192, 128]))}, 1024)), show.t8(Done{(WS.Idle{}, WS.Message{2, of(octets([192, 128]))})}))
    fx("feed_message_too_big", show.t8(WS.feed(WS.Open{2, of("abc")}, WS.Frame{True{}, 0, of("de")}, 4)), show.t8(Fail{(1009, "message over the size limit")}))
    fx("close_payload", show.t3(WS.close.payload(1000, of("bye"))), show.t3(of("\u{3}\u{e8}bye")))
    fx("close_parse", show.t12(WS.close.parse(of("\u{3}\u{e8}bye"))), show.t12(Done{(1000, of("bye"))}))
    fx("close_empty", show.t12(WS.close.parse(Bytes.new(0))), show.t12(Done{(1005, Bytes.new(0))}))
    fx("close_one_byte", show.t12(WS.close.parse(of("\u{3}"))), show.t12(Fail{(1002, "close payload of one byte")}))
    fx("close_reserved_code", show.t12(WS.close.parse(of("\u{3}\u{ed}"))), show.t12(Fail{(1002, "invalid close code")}))
    fx("close_bad_reason", show.t12(WS.close.parse(of(octets([3, 232, 192])))), show.t12(Fail{(1007, "close reason is not UTF-8")}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    IO.print("PASS 56 fixtures")
