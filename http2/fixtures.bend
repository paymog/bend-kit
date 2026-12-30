# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-bytes@0.4.4.0/bytes.bend as Bytes
import ./http2.bend as H
import ./huffman.bend as Huff
import ./hpack.bend as Hp
import ./huffman-round-proof.bend as HuffRound

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def raw(+len: U32, +kind: U32, +flags: U32, +stream: U32, payload: Bytes.Bytes) -> Bytes.Bytes:
  Bytes.append(Bytes.set.u32be(Bytes.set(Bytes.set(Bytes.put(Bytes.new(9), 0, 3, True{}, len), 3, kind), 4, flags), 5, stream), payload)

def hp.hex(m: Maybe<&1, Hp.State & Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case None{}:
      None{}
    case Some{(state, b)}:
      Some{Bytes.to_hex(b)}

def hp.decode(hex: String, st: Hp.State) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  Maybe.bind(&1, Bytes.Bytes, Hp.State & List<&2, Hp.Field>, Bytes.from_hex(hex), b => Hp.decode(b, st))

def hp.after(hex: String, m: Maybe<&1, Hp.State & List<&2, Hp.Field>>) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  match m:
    case None{}:
      None{}
    case Some{(state, fields)}:
      hp.decode(hex, state)

def hp.result(m: Maybe<&1, Hp.State & List<&2, Hp.Field>>) -> Maybe<&1, U32 & List<&2, Hp.Field>>:
  match m:
    case None{}:
      None{}
    case Some{(Hp.State{entries, size, capacity, allowed, pending, minimum}, fields)}:
      Some{(size, fields)}

def hp.next(fields: List<&2, Hp.Field>, huff: Bool, m: Maybe<&1, Hp.State & Bytes.Bytes>) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  match m:
    case None{}:
      None{}
    case Some{(state, previous)}:
      Hp.encode(fields, huff, state)

def req.fields1() -> List<&2, Hp.Field>:
  [Hp.Field{":method", "GET", 0}, Hp.Field{":scheme", "http", 0}, Hp.Field{":path", "/", 0}, Hp.Field{":authority", "www.example.com", 0}]

def req.fields2() -> List<&2, Hp.Field>:
  List.append(&2, Hp.Field, req.fields1(), [Hp.Field{"cache-control", "no-cache", 0}])

def req.fields3() -> List<&2, Hp.Field>:
  [Hp.Field{":method", "GET", 0}, Hp.Field{":scheme", "https", 0}, Hp.Field{":path", "/index.html", 0}, Hp.Field{":authority", "www.example.com", 0}, Hp.Field{"custom-key", "custom-value", 0}]

def req.hex1(huff: Bool) -> String:
  match huff:
    case False{}:
      "828684410f7777772e6578616d706c652e636f6d"
    case True{}:
      "828684418cf1e3c2e5f23a6ba0ab90f4ff"

def req.hex2(huff: Bool) -> String:
  match huff:
    case False{}:
      "828684be58086e6f2d6361636865"
    case True{}:
      "828684be5886a8eb10649cbf"

def req.hex3(huff: Bool) -> String:
  match huff:
    case False{}:
      "828785bf400a637573746f6d2d6b65790c637573746f6d2d76616c7565"
    case True{}:
      "828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf"

def req.enc1(huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  Hp.encode(req.fields1(), huff, Hp.new(4096))

def req.enc2(+huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  hp.next(req.fields2(), huff, req.enc1(huff))

def req.enc3(+huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  hp.next(req.fields3(), huff, req.enc2(huff))

def req.dec1(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.decode(req.hex1(huff), Hp.new(4096))

def req.dec2(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.after(req.hex2(huff), req.dec1(huff))

def req.dec3(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.after(req.hex3(huff), req.dec2(huff))

def res.fields1() -> List<&2, Hp.Field>:
  [Hp.Field{":status", "302", 0}, Hp.Field{"cache-control", "private", 0}, Hp.Field{"date", "Mon, 21 Oct 2013 20:13:21 GMT", 0}, Hp.Field{"location", "https://www.example.com", 0}]

def res.fields2() -> List<&2, Hp.Field>:
  [Hp.Field{":status", "307", 0}, Hp.Field{"cache-control", "private", 0}, Hp.Field{"date", "Mon, 21 Oct 2013 20:13:21 GMT", 0}, Hp.Field{"location", "https://www.example.com", 0}]

def res.fields3() -> List<&2, Hp.Field>:
  [Hp.Field{":status", "200", 0}, Hp.Field{"cache-control", "private", 0}, Hp.Field{"date", "Mon, 21 Oct 2013 20:13:22 GMT", 0}, Hp.Field{"location", "https://www.example.com", 0}, Hp.Field{"content-encoding", "gzip", 0}, Hp.Field{"set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1", 0}]

def res.hex1(huff: Bool) -> String:
  match huff:
    case False{}:
      "4803333032580770726976617465611d4d6f6e2c203231204f637420323031332032303a31333a323120474d546e1768747470733a2f2f7777772e6578616d706c652e636f6d"
    case True{}:
      "488264025885aec3771a4b6196d07abe941054d444a8200595040b8166e082a62d1bff6e919d29ad171863c78f0b97c8e9ae82ae43d3"

def res.hex2(huff: Bool) -> String:
  match huff:
    case False{}:
      "4803333037c1c0bf"
    case True{}:
      "4883640effc1c0bf"

def res.hex3(huff: Bool) -> String:
  match huff:
    case False{}:
      "88c1611d4d6f6e2c203231204f637420323031332032303a31333a323220474d54c05a04677a69707738666f6f3d4153444a4b48514b425a584f5157454f50495541585157454f49553b206d61782d6167653d333630303b2076657273696f6e3d31"
    case True{}:
      "88c16196d07abe941054d444a8200595040b8166e084a62d1bffc05a839bd9ab77ad94e7821dd7f2e6c7b335dfdfcd5b3960d5af27087f3672c1ab270fb5291f9587316065c003ed4ee5b1063d5007"

def res.enc1(huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  Hp.encode(res.fields1(), huff, Hp.new(256))

def res.enc2(+huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  hp.next(res.fields2(), huff, res.enc1(huff))

def res.enc3(+huff: Bool) -> Maybe<&1, Hp.State & Bytes.Bytes>:
  hp.next(res.fields3(), huff, res.enc2(huff))

def res.dec1(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.decode(res.hex1(huff), Hp.new(256))

def res.dec2(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.after(res.hex2(huff), res.dec1(huff))

def res.dec3(+huff: Bool) -> Maybe<&1, Hp.State & List<&2, Hp.Field>>:
  hp.after(res.hex3(huff), res.dec2(huff))

def client.preface(r: H.Client & Bytes.Bytes) -> String:
  (c, preface) = r
  Bytes.to_hex(preface)

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t2(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t3(v: H.Frame) -> String:
  match v:
    case H.Frame{x0, x1, x2, x3}:
      "Frame{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ show.t2(x3) ++ "}"

def show.t4(v: H.Error) -> String:
  match v:
    case H.Error{x0, x1, x2}:
      "Error{" ++ U32.show(x0) ++ ", " ++ Bool.show(x1) ++ ", " ++ U32.show(x2) ++ "}"

def show.t1(v: H.Decode) -> String:
  match v:
    case H.Need{x0}:
      "Need{" ++ show.t2(x0) ++ "}"
    case H.Got{x0, x1}:
      "Got{" ++ show.t3(x0) ++ ", " ++ show.t2(x1) ++ "}"
    case H.Bad{x0}:
      "Bad{" ++ show.t4(x0) ++ "}"

def show.t5(r: Result<&1, &1, H.Error, Bytes.Bytes>) -> String:
  match r:
    case Fail{e}:
      "Fail{" ++ show.t4(e) ++ "}"
    case Done{v}:
      "Done{" ++ show.t2(v) ++ "}"

def show.t6(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t2(x) ++ "}"

def show.t7(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t11(v: Hp.Field) -> String:
  match v:
    case Hp.Field{x0, x1, x2}:
      "Field{" ++ show.str(x0) ++ ", " ++ show.str(x1) ++ ", " ++ U32.show(x2) ++ "}"

def show.t10.go(xs: List<&2, Hp.Field>) -> String:
  match xs:
    case Nil{}:
      "]"
    case Con{h, t}:
      show.t11(h) ++ " " ++ show.t10.go(t)

def show.t10(xs: List<&2, Hp.Field>) -> String:
  "[" ++ show.t10.go(xs)

def show.t9(p: U32 & List<&2, Hp.Field>) -> String:
  (a, b) = p
  "(" ++ U32.show(a) ++ ", " ++ show.t10(b) ++ ")"

def show.t8(m: Maybe<&1, U32 & List<&2, Hp.Field>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t9(x) ++ "}"

def show.t15(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def show.t14(v: Hp.State) -> String:
  match v:
    case Hp.State{x0, x1, x2, x3, x4, x5}:
      "State{" ++ show.t10(x0) ++ ", " ++ U32.show(x1) ++ ", " ++ U32.show(x2) ++ ", " ++ U32.show(x3) ++ ", " ++ show.t15(x4) ++ ", " ++ show.t15(x5) ++ "}"

def show.t13(p: Hp.State & List<&2, Hp.Field>) -> String:
  (a, b) = p
  "(" ++ show.t14(a) ++ ", " ++ show.t10(b) ++ ")"

def show.t12(m: Maybe<&1, Hp.State & List<&2, Hp.Field>>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t13(x) ++ "}"

def show.t16(m: Maybe<&1, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ U32.show(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("data_stream_zero", show.t1(H.parse(16384, raw(0, 0, 0, 0, Bytes.new(0)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("data_padding_missing", show.t1(H.parse(16384, raw(0, 0, 8, 1, Bytes.new(0)))), show.t1(H.Bad{H.Error{6, False{}, 1}}))
    fx("data_padding_overrun", show.t1(H.parse(16384, raw(2, 0, 8, 1, Bytes.set(Bytes.new(2), 0, 2)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("headers_stream_zero", show.t1(H.parse(16384, raw(0, 1, 0, 0, Bytes.new(0)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("headers_priority_short", show.t1(H.parse(16384, raw(4, 1, 32, 1, Bytes.new(4)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("headers_padding_overrun", show.t1(H.parse(16384, raw(2, 1, 8, 1, Bytes.set(Bytes.new(2), 0, 2)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("priority_size", show.t1(H.parse(16384, raw(4, 2, 0, 3, Bytes.new(4)))), show.t1(H.Bad{H.Error{6, False{}, 3}}))
    fx("priority_stream_zero", show.t1(H.parse(16384, raw(5, 2, 0, 0, Bytes.new(5)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("reset_size", show.t1(H.parse(16384, raw(3, 3, 0, 1, Bytes.new(3)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("reset_stream_zero", show.t1(H.parse(16384, raw(4, 3, 0, 0, Bytes.new(4)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("settings_stream", show.t1(H.parse(16384, raw(0, 4, 0, 1, Bytes.new(0)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("settings_ack_payload", show.t1(H.parse(16384, raw(6, 4, 1, 0, Bytes.new(6)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("settings_size", show.t1(H.parse(16384, raw(5, 4, 0, 0, Bytes.new(5)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("settings_push_value", show.t1(H.parse(16384, raw(6, 4, 0, 0, Bytes.set.u32be(Bytes.set.u16be(Bytes.new(6), 0, 2), 2, 2)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("settings_window_value", show.t1(H.parse(16384, raw(6, 4, 0, 0, Bytes.set.u32be(Bytes.set.u16be(Bytes.new(6), 0, 4), 2, 2147483648)))), show.t1(H.Bad{H.Error{3, True{}, 0}}))
    fx("settings_frame_value", show.t1(H.parse(16384, raw(6, 4, 0, 0, Bytes.set.u32be(Bytes.set.u16be(Bytes.new(6), 0, 5), 2, 16383)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("push_size", show.t1(H.parse(16384, raw(3, 5, 0, 1, Bytes.new(3)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("push_stream_zero", show.t1(H.parse(16384, raw(4, 5, 0, 0, Bytes.set.u32be(Bytes.new(4), 0, 2)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("push_promised_zero", show.t1(H.parse(16384, raw(4, 5, 0, 1, Bytes.new(4)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("push_padding_overrun", show.t1(H.parse(16384, raw(6, 5, 8, 1, Bytes.set(Bytes.set.u32be(Bytes.new(6), 1, 2), 0, 2)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("ping_size", show.t1(H.parse(16384, raw(7, 6, 0, 0, Bytes.new(7)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("ping_stream", show.t1(H.parse(16384, raw(8, 6, 0, 1, Bytes.new(8)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("goaway_size", show.t1(H.parse(16384, raw(7, 7, 0, 0, Bytes.new(7)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("goaway_stream", show.t1(H.parse(16384, raw(8, 7, 0, 1, Bytes.new(8)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("window_size", show.t1(H.parse(16384, raw(3, 8, 0, 3, Bytes.new(3)))), show.t1(H.Bad{H.Error{6, False{}, 3}}))
    fx("window_zero", show.t1(H.parse(16384, raw(4, 8, 0, 3, Bytes.new(4)))), show.t1(H.Bad{H.Error{1, False{}, 3}}))
    fx("continuation_stream", show.t1(H.parse(16384, raw(0, 9, 0, 0, Bytes.new(0)))), show.t1(H.Bad{H.Error{1, True{}, 0}}))
    fx("oversized", show.t1(H.parse(16384, raw(16385, 0, 0, 1, Bytes.new(0)))), show.t1(H.Bad{H.Error{6, False{}, 1}}))
    fx("oversized_headers", show.t1(H.parse(16384, raw(16385, 1, 0, 1, Bytes.new(0)))), show.t1(H.Bad{H.Error{6, True{}, 0}}))
    fx("partial_payload", show.t1(H.parse(16384, raw(2, 0, 0, 1, Bytes.from_string("x")))), show.t1(H.Need{raw(2, 0, 0, 1, Bytes.from_string("x"))}))
    fx("unknown_type", show.t1(H.parse(16384, raw(1, 255, 128, 7, Bytes.from_string("x")))), show.t1(H.Got{H.Frame{255, 128, 7, Bytes.from_string("x")}, Bytes.new(0)}))
    fx("reserved_stream_bit", show.t1(H.parse(16384, raw(0, 0, 0, 2147483649, Bytes.new(0)))), show.t1(H.Got{H.Frame{0, 0, 1, Bytes.new(0)}, Bytes.new(0)}))
    fx("unused_received_flag", show.t1(H.parse(16384, raw(0, 1, 128, 1, Bytes.new(0)))), show.t1(H.Got{H.Frame{1, 128, 1, Bytes.new(0)}, Bytes.new(0)}))
    fx("unused_sent_flag", show.t5(H.encode(16384, H.Frame{1, 128, 1, Bytes.new(0)})), show.t5(Fail{H.Error{1, True{}, 0}}))
    fx("huffman_encode_www", show.t6(Huff.encode("www.example.com")), show.t6(Bytes.from_hex("f1e3c2e5f23a6ba0ab90f4ff")))
    fx("huffman_bad_padding", show.t7(HuffRound.after(Bytes.from_hex("f1e3c2e5f23a6ba0ab90f4fe"))), show.t7(None{}))
    fx("huffman_eos", show.t7(HuffRound.after(Bytes.from_hex("ffffffff"))), show.t7(None{}))
    fx("hpack_c2_indexed_encode", show.t7(hp.hex(Hp.encode([Hp.Field{"custom-key", "custom-header", 0}], False{}, Hp.new(4096)))), show.t7(Some{"400a637573746f6d2d6b65790d637573746f6d2d686561646572"}))
    fx("hpack_c2_indexed_decode", show.t8(hp.result(hp.decode("400a637573746f6d2d6b65790d637573746f6d2d686561646572", Hp.new(4096)))), show.t8(Some{(55, [Hp.Field{"custom-key", "custom-header", 0}])}))
    fx("hpack_c2_without_encode", show.t7(hp.hex(Hp.encode([Hp.Field{":path", "/sample/path", 1}], False{}, Hp.new(4096)))), show.t7(Some{"040c2f73616d706c652f70617468"}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("hpack_c2_without_decode", show.t8(hp.result(hp.decode("040c2f73616d706c652f70617468", Hp.new(4096)))), show.t8(Some{(0, [Hp.Field{":path", "/sample/path", 1}])}))
    fx("hpack_c2_never_encode", show.t7(hp.hex(Hp.encode([Hp.Field{"password", "secret", 2}], False{}, Hp.new(4096)))), show.t7(Some{"100870617373776f726406736563726574"}))
    fx("hpack_c2_never_decode", show.t8(hp.result(hp.decode("100870617373776f726406736563726574", Hp.new(4096)))), show.t8(Some{(0, [Hp.Field{"password", "secret", 2}])}))
    fx("hpack_c2_static_encode", show.t7(hp.hex(Hp.encode([Hp.Field{":method", "GET", 0}], False{}, Hp.new(4096)))), show.t7(Some{"82"}))
    fx("hpack_c2_static_decode", show.t8(hp.result(hp.decode("82", Hp.new(4096)))), show.t8(Some{(0, [Hp.Field{":method", "GET", 0}])}))
    fx("hpack_c3_1_encode", show.t7(hp.hex(req.enc1(False{}))), show.t7(Some{req.hex1(False{})}))
    fx("hpack_c3_1_decode", show.t8(hp.result(req.dec1(False{}))), show.t8(Some{(57, req.fields1())}))
    fx("hpack_c3_2_encode", show.t7(hp.hex(req.enc2(False{}))), show.t7(Some{req.hex2(False{})}))
    fx("hpack_c3_2_decode", show.t8(hp.result(req.dec2(False{}))), show.t8(Some{(110, req.fields2())}))
    fx("hpack_c3_3_encode", show.t7(hp.hex(req.enc3(False{}))), show.t7(Some{req.hex3(False{})}))
    fx("hpack_c3_3_decode", show.t8(hp.result(req.dec3(False{}))), show.t8(Some{(164, req.fields3())}))
    fx("hpack_c4_1_encode", show.t7(hp.hex(req.enc1(True{}))), show.t7(Some{req.hex1(True{})}))
    fx("hpack_c4_1_decode", show.t8(hp.result(req.dec1(True{}))), show.t8(Some{(57, req.fields1())}))
    fx("hpack_c4_2_encode", show.t7(hp.hex(req.enc2(True{}))), show.t7(Some{req.hex2(True{})}))
    fx("hpack_c4_2_decode", show.t8(hp.result(req.dec2(True{}))), show.t8(Some{(110, req.fields2())}))
    fx("hpack_c4_3_encode", show.t7(hp.hex(req.enc3(True{}))), show.t7(Some{req.hex3(True{})}))
    fx("hpack_c4_3_decode", show.t8(hp.result(req.dec3(True{}))), show.t8(Some{(164, req.fields3())}))
    fx("hpack_c5_1_encode", show.t7(hp.hex(res.enc1(False{}))), show.t7(Some{res.hex1(False{})}))
    fx("hpack_c5_1_decode", show.t8(hp.result(res.dec1(False{}))), show.t8(Some{(222, res.fields1())}))
    fx("hpack_c5_2_encode", show.t7(hp.hex(res.enc2(False{}))), show.t7(Some{res.hex2(False{})}))
    fx("hpack_c5_2_decode", show.t8(hp.result(res.dec2(False{}))), show.t8(Some{(222, res.fields2())}))
    fx("hpack_c5_3_encode", show.t7(hp.hex(res.enc3(False{}))), show.t7(Some{res.hex3(False{})}))
    fx("hpack_c5_3_decode", show.t8(hp.result(res.dec3(False{}))), show.t8(Some{(215, res.fields3())}))
    fx("hpack_c6_1_encode", show.t7(hp.hex(res.enc1(True{}))), show.t7(Some{res.hex1(True{})}))
    fx("hpack_c6_1_decode", show.t8(hp.result(res.dec1(True{}))), show.t8(Some{(222, res.fields1())}))
    fx("hpack_c6_2_encode", show.t7(hp.hex(res.enc2(True{}))), show.t7(Some{res.hex2(True{})}))
    fx("hpack_c6_2_decode", show.t8(hp.result(res.dec2(True{}))), show.t8(Some{(222, res.fields2())}))
    fx("hpack_c6_3_encode", show.t7(hp.hex(res.enc3(True{}))), show.t7(Some{res.hex3(True{})}))
    fx("hpack_c6_3_decode", show.t8(hp.result(res.dec3(True{}))), show.t8(Some{(215, res.fields3())}))
    fx("hpack_bad_zero_index", show.t12(hp.decode("80", Hp.new(4096))), show.t12(None{}))
    fx("hpack_bad_dynamic_index", show.t12(hp.decode("be", Hp.new(4096))), show.t12(None{}))
    fx("hpack_short_integer", show.t12(hp.decode("ff", Hp.new(4096))), show.t12(None{}))
    fx("hpack_overflow_integer", show.t12(hp.decode("ff8080808010", Hp.new(4096))), show.t12(None{}))
    fx("hpack_bad_huffman", show.t12(hp.decode("4081ff00", Hp.new(4096))), show.t12(None{}))
    fx("hpack_late_size_update", show.t12(hp.decode("8220", Hp.new(4096))), show.t12(None{}))
    fx("hpack_large_size_update", show.t12(hp.decode("3fe201", Hp.new(256))), show.t12(None{}))
    fx("hpack_missing_size_update", show.t12(hp.decode("82", Hp.set_limit(128, Hp.new(256)))), show.t12(None{}))
    fx("hpack_skipped_minimum_size", show.t12(hp.decode("3f61", Hp.set_limit(128, Hp.set_limit(64, Hp.new(256))))), show.t12(None{}))
    # Three 34-byte entries, then one 36-byte entry. Only the newest two fit.
    fx("hpack_evict_oldest", show.t8(hp.result(hp.after("bebf", hp.decode("40016101314001620132400163013340016403343434", Hp.new(102))))),
      show.t8(Some{(70, [Hp.Field{"d", "444", 0}, Hp.Field{"c", "3", 0}])}))
    fx("hpack_oversize_evicts", show.t8(hp.result(hp.decode("400a637573746f6d2d6b65790d637573746f6d2d686561646572", Hp.new(0)))), show.t8(Some{(0, [Hp.Field{"custom-key", "custom-header", 0}])}))
    fx("hpack_invalid_octet", show.t7(hp.hex(Hp.encode([Hp.Field{"x", "€", 0}], False{}, Hp.new(4096)))), show.t7(None{}))

def run.part2() -> IO(Unit):
  do IO<Unit>:
    fx("client_preface", client.preface(H.client.start()), "505249202a20485454502f322e300d0a0d0a534d0d0a0d0a000006040000000000000200000000")
    fx("client_window_update_overflow", show.t16(H.client.window.plus(2147483647, 1)), show.t16(None{}))
    fx("client_window_update_negative", show.t16(H.client.window.plus(4294967295, 1)), show.t16(Some{0}))
    fx("client_settings_window_overflow", show.t16(H.client.window.adjust(2147483647, 1)), show.t16(None{}))
    fx("client_settings_window_negative", show.t16(H.client.window.adjust(0, 4294967295)), show.t16(Some{4294967295}))
    fx("client_settings_window_underflow", show.t16(H.client.window.adjust(2147483648, 4294967295)), show.t16(None{}))
    fx("client_settings_window_recovers", show.t16(H.client.window.adjust(4294967295, 1)), show.t16(Some{0}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    run.part2()
    IO.print("PASS 87 fixtures")
