# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import ./cbor.bend as Cbor
import bend-kit-bytes@0.4.0.0/bytes.bend as Bytes

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def got(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case Some{b}:
      b
    case None{}:
      Bytes.new(0)

# Hex digits to Bytes (none on a typo, which then fails its law).
def hx(s: String) -> Bytes.Bytes:
  got(Bytes.from_hex(s))

def dh(s: String) -> Maybe<&1, Cbor.Val>:
  Cbor.decode(hx(s))

def hexed(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, String>:
  match m:
    case Some{b}:
      Some{Bytes.to_hex(b)}
    case None{}:
      None{}

def eh(v: Cbor.Val) -> Maybe<&2, String>:
  hexed(Cbor.encode(v))

def u(+n: U32) -> Cbor.Val:
  Cbor.UInt{Cbor.W64{0, n}}

def ng(+n: U32) -> Cbor.Val:
  Cbor.NInt{Cbor.W64{0, n}}

def t(s: String) -> Cbor.Val:
  Cbor.TStr{Bytes.from_string(s)}

def th(s: String) -> Cbor.Val:
  Cbor.TStr{hx(s)}

def bs(s: String) -> Cbor.Val:
  Cbor.BStr{hx(s)}

def tg(+n: U32, v: Cbor.Val) -> Cbor.Val:
  Cbor.Tag{Cbor.W64{0, n}, v}

def hf(+bits: U32) -> Cbor.Val:
  Cbor.Flt{Cbor.Half{bits}}

def sg(+bits: U32) -> Cbor.Val:
  Cbor.Flt{Cbor.Single{bits}}

def db(+hi: U32, +lo: U32) -> Cbor.Val:
  Cbor.Flt{Cbor.Double{Cbor.W64{hi, lo}}}

def show.str(s: String) -> String:
  "<" ++ s ++ ">"

def show.t1(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.str(x) ++ "}"

def show.t4(v: Cbor.W64) -> String:
  match v:
    case Cbor.W64{x0, x1}:
      "W64{" ++ U32.show(x0) ++ ", " ++ U32.show(x1) ++ "}"

def show.t5(v: Bytes.Bytes) -> String:
  Bytes.to_hex(v)

def show.t7(m: Maybe<&1, Bytes.Bytes>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t5(x) ++ "}"

def show.t3(v: Cbor.Val) -> String:
  show.t7(Cbor.encode(v))

def show.t2(m: Maybe<&1, Cbor.Val>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some{" ++ show.t3(x) ++ "}"

def run.part0() -> IO(Unit):
  do IO<Unit>:
    # RFC 8949 Appendix A: each preferred encoding, from its value. roundtrip gives the decode direction.
    fx("enc_zero", show.t1(eh(u(0))), show.t1(Some{"00"}))
    fx("enc_one", show.t1(eh(u(1))), show.t1(Some{"01"}))
    fx("enc_ten", show.t1(eh(u(10))), show.t1(Some{"0a"}))
    fx("enc_u23", show.t1(eh(u(23))), show.t1(Some{"17"}))
    fx("enc_u24", show.t1(eh(u(24))), show.t1(Some{"1818"}))
    fx("enc_u25", show.t1(eh(u(25))), show.t1(Some{"1819"}))
    fx("enc_u100", show.t1(eh(u(100))), show.t1(Some{"1864"}))
    fx("enc_u1000", show.t1(eh(u(1000))), show.t1(Some{"1903e8"}))
    fx("enc_u1000000", show.t1(eh(u(1000000))), show.t1(Some{"1a000f4240"}))
    fx("enc_u1e12", show.t1(eh(Cbor.UInt{Cbor.W64{232, 3567587328}})), show.t1(Some{"1b000000e8d4a51000"}))
    fx("enc_u64_max", show.t1(eh(Cbor.UInt{Cbor.W64{4294967295, 4294967295}})), show.t1(Some{"1bffffffffffffffff"}))
    fx("enc_bignum", show.t1(eh(tg(2, bs("010000000000000000")))), show.t1(Some{"c249010000000000000000"}))
    fx("enc_nint_max", show.t1(eh(Cbor.NInt{Cbor.W64{4294967295, 4294967295}})), show.t1(Some{"3bffffffffffffffff"}))
    fx("enc_negbignum", show.t1(eh(tg(3, bs("010000000000000000")))), show.t1(Some{"c349010000000000000000"}))
    fx("enc_negative_one", show.t1(eh(ng(0))), show.t1(Some{"20"}))
    fx("enc_neg10", show.t1(eh(ng(9))), show.t1(Some{"29"}))
    fx("enc_neg100", show.t1(eh(ng(99))), show.t1(Some{"3863"}))
    fx("enc_neg1000", show.t1(eh(ng(999))), show.t1(Some{"3903e7"}))
    fx("enc_half_zero", show.t1(eh(hf(0))), show.t1(Some{"f90000"}))
    fx("enc_half_negzero", show.t1(eh(hf(32768))), show.t1(Some{"f98000"}))
    fx("enc_half", show.t1(eh(hf(15360))), show.t1(Some{"f93c00"}))
    fx("enc_double_1_1", show.t1(eh(db(1072798105, 2576980378))), show.t1(Some{"fb3ff199999999999a"}))
    fx("enc_half_1_5", show.t1(eh(hf(15872))), show.t1(Some{"f93e00"}))
    fx("enc_half_65504", show.t1(eh(hf(31743))), show.t1(Some{"f97bff"}))
    fx("enc_single_100000", show.t1(eh(sg(1203982336))), show.t1(Some{"fa47c35000"}))
    fx("enc_single_max", show.t1(eh(sg(2139095039))), show.t1(Some{"fa7f7fffff"}))
    fx("enc_double_1e300", show.t1(eh(db(2117592124, 2281731484))), show.t1(Some{"fb7e37e43c8800759c"}))
    fx("enc_half_subnormal", show.t1(eh(hf(1))), show.t1(Some{"f90001"}))
    fx("enc_half_min_normal", show.t1(eh(hf(1024))), show.t1(Some{"f90400"}))
    fx("enc_half_neg4", show.t1(eh(hf(50176))), show.t1(Some{"f9c400"}))
    fx("enc_double_neg4_1", show.t1(eh(db(3222300262, 1717986918))), show.t1(Some{"fbc010666666666666"}))
    fx("enc_half_inf", show.t1(eh(hf(31744))), show.t1(Some{"f97c00"}))
    fx("enc_half_nan", show.t1(eh(hf(32256))), show.t1(Some{"f97e00"}))
    fx("enc_half_neginf", show.t1(eh(hf(64512))), show.t1(Some{"f9fc00"}))
    fx("enc_single_inf", show.t1(eh(sg(2139095040))), show.t1(Some{"fa7f800000"}))
    fx("enc_single_nan", show.t1(eh(sg(2143289344))), show.t1(Some{"fa7fc00000"}))
    fx("enc_single_neginf", show.t1(eh(sg(4286578688))), show.t1(Some{"faff800000"}))
    fx("enc_double_inf", show.t1(eh(db(2146435072, 0))), show.t1(Some{"fb7ff0000000000000"}))
    fx("enc_double_nan", show.t1(eh(db(2146959360, 0))), show.t1(Some{"fb7ff8000000000000"}))
    fx("enc_double_neginf", show.t1(eh(db(4293918720, 0))), show.t1(Some{"fbfff0000000000000"}))

def run.part1() -> IO(Unit):
  do IO<Unit>:
    fx("enc_single", show.t1(eh(sg(1065353216))), show.t1(Some{"fa3f800000"}))
    fx("enc_double", show.t1(eh(db(1072693248, 0))), show.t1(Some{"fb3ff0000000000000"}))
    fx("enc_false", show.t1(eh(Cbor.Sim{Cbor.SFalse{}})), show.t1(Some{"f4"}))
    fx("enc_true", show.t1(eh(Cbor.Sim{Cbor.STrue{}})), show.t1(Some{"f5"}))
    fx("enc_null", show.t1(eh(Cbor.Sim{Cbor.SNull{}})), show.t1(Some{"f6"}))
    fx("enc_undefined", show.t1(eh(Cbor.Sim{Cbor.SUndefined{}})), show.t1(Some{"f7"}))
    fx("enc_simple16", show.t1(eh(Cbor.Sim{Cbor.Other{16}})), show.t1(Some{"f0"}))
    fx("enc_simple32", show.t1(eh(Cbor.Sim{Cbor.Other{32}})), show.t1(Some{"f820"}))
    fx("enc_simple255", show.t1(eh(Cbor.Sim{Cbor.Other{255}})), show.t1(Some{"f8ff"}))
    fx("enc_tag_datetime", show.t1(eh(tg(0, t("2013-03-21T20:04:00Z")))), show.t1(Some{"c074323031332d30332d32315432303a30343a30305a"}))
    fx("enc_tag_epoch", show.t1(eh(tg(1, u(1363896240)))), show.t1(Some{"c11a514b67b0"}))
    fx("enc_tag_epoch_float", show.t1(eh(tg(1, db(1104433881, 3961520128)))), show.t1(Some{"c1fb41d452d9ec200000"}))
    fx("enc_tag_base16", show.t1(eh(tg(23, bs("01020304")))), show.t1(Some{"d74401020304"}))
    fx("enc_tag_cbor", show.t1(eh(tg(24, bs("6449455446")))), show.t1(Some{"d818456449455446"}))
    fx("enc_tag_uri", show.t1(eh(tg(32, t("http://www.example.com")))), show.t1(Some{"d82076687474703a2f2f7777772e6578616d706c652e636f6d"}))
    fx("enc_bytes_empty", show.t1(eh(bs(""))), show.t1(Some{"40"}))
    fx("enc_bytes", show.t1(eh(bs("01020304"))), show.t1(Some{"4401020304"}))
    fx("enc_text_empty", show.t1(eh(t(""))), show.t1(Some{"60"}))
    fx("enc_text", show.t1(eh(t("a"))), show.t1(Some{"6161"}))
    fx("enc_text_ietf", show.t1(eh(t("IETF"))), show.t1(Some{"6449455446"}))
    fx("enc_text_escapes", show.t1(eh(th("225c"))), show.t1(Some{"62225c"}))
    fx("enc_text_u_umlaut", show.t1(eh(th("c3bc"))), show.t1(Some{"62c3bc"}))
    fx("enc_text_water", show.t1(eh(th("e6b0b4"))), show.t1(Some{"63e6b0b4"}))
    fx("enc_text_four_byte", show.t1(eh(th("f0908591"))), show.t1(Some{"64f0908591"}))
    fx("enc_array_empty", show.t1(eh(Cbor.Arr{[]})), show.t1(Some{"80"}))
    fx("enc_array", show.t1(eh(Cbor.Arr{[u(1), u(2), u(3)]})), show.t1(Some{"83010203"}))
    fx("enc_array_nested", show.t1(eh(Cbor.Arr{[u(1), Cbor.Arr{[u(2), u(3)]}, Cbor.Arr{[u(4), u(5)]}]})), show.t1(Some{"8301820203820405"}))
    fx("enc_array_25", show.t1(eh(Cbor.Arr{[u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14), u(15), u(16), u(17), u(18), u(19), u(20), u(21), u(22), u(23), u(24), u(25)]})), show.t1(Some{"98190102030405060708090a0b0c0d0e0f101112131415161718181819"}))
    fx("enc_map_empty", show.t1(eh(Cbor.Obj{[]})), show.t1(Some{"a0"}))
    fx("enc_map", show.t1(eh(Cbor.Obj{[(u(1), u(2)), (u(3), u(4))]})), show.t1(Some{"a201020304"}))
    fx("enc_map_text", show.t1(eh(Cbor.Obj{[(t("a"), u(1)), (t("b"), Cbor.Arr{[u(2), u(3)]})]})), show.t1(Some{"a26161016162820203"}))
    fx("enc_array_map", show.t1(eh(Cbor.Arr{[t("a"), Cbor.Obj{[(t("b"), t("c"))]}]})), show.t1(Some{"826161a161626163"}))
    fx("enc_map_five", show.t1(eh(Cbor.Obj{[(t("a"), t("A")), (t("b"), t("B")), (t("c"), t("C")), (t("d"), t("D")), (t("e"), t("E"))]})), show.t1(Some{"a56161614161626142616361436164614461656145"}))
    fx("enc_u255", show.t1(eh(u(255))), show.t1(Some{"18ff"}))
    fx("enc_u256", show.t1(eh(u(256))), show.t1(Some{"190100"}))
    fx("enc_u65535", show.t1(eh(u(65535))), show.t1(Some{"19ffff"}))
    fx("enc_u65536", show.t1(eh(u(65536))), show.t1(Some{"1a00010000"}))
    fx("enc_u32_boundary", show.t1(eh(u(4294967295))), show.t1(Some{"1affffffff"}))
    fx("enc_u2_32", show.t1(eh(Cbor.UInt{Cbor.W64{1, 0}})), show.t1(Some{"1b0000000100000000"}))
    fx("enc_neg24", show.t1(eh(ng(24))), show.t1(Some{"3818"}))

def run.part2() -> IO(Unit):
  do IO<Unit>:
    fx("enc_tag_u64", show.t1(eh(Cbor.Tag{Cbor.W64{4294967295, 4294967295}, u(0)})), show.t1(Some{"dbffffffffffffffff00"}))
    fx("enc_array_24", show.t1(eh(Cbor.Arr{[u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0), u(0)]})), show.t1(Some{"9818000000000000000000000000000000000000000000000000"}))
    fx("enc_bytes_24", show.t1(eh(bs("616161616161616161616161616161616161616161616161"))), show.t1(Some{"5818616161616161616161616161616161616161616161616161"}))
    fx("enc_map_one", show.t1(eh(Cbor.Obj{[(u(1), u(2))]})), show.t1(Some{"a10102"}))
    # Appendix A indefinite forms decode to definite values.
    fx("dec_indef_bytes", show.t2(dh("5f42010243030405ff")), show.t2(Some{bs("0102030405")}))
    fx("dec_indef_text", show.t2(dh("7f657374726561646d696e67ff")), show.t2(Some{t("streaming")}))
    fx("dec_indef_bytes_none", show.t2(dh("5fff")), show.t2(Some{bs("")}))
    fx("dec_indef_text_none", show.t2(dh("7fff")), show.t2(Some{t("")}))
    fx("dec_indef_text_utf8", show.t2(dh("7f62c3bc63e6b0b4ff")), show.t2(Some{th("c3bce6b0b4")}))
    fx("dec_indef_array_empty", show.t2(dh("9fff")), show.t2(Some{Cbor.Arr{[]}}))
    fx("dec_indef_array_nested", show.t2(dh("9f018202039f0405ffff")), show.t2(Some{Cbor.Arr{[u(1), Cbor.Arr{[u(2), u(3)]}, Cbor.Arr{[u(4), u(5)]}]}}))
    fx("dec_indef_array_outer", show.t2(dh("9f01820203820405ff")), show.t2(Some{Cbor.Arr{[u(1), Cbor.Arr{[u(2), u(3)]}, Cbor.Arr{[u(4), u(5)]}]}}))
    fx("dec_indef_array_last", show.t2(dh("83018202039f0405ff")), show.t2(Some{Cbor.Arr{[u(1), Cbor.Arr{[u(2), u(3)]}, Cbor.Arr{[u(4), u(5)]}]}}))
    fx("dec_indef_array_middle", show.t2(dh("83019f0203ff820405")), show.t2(Some{Cbor.Arr{[u(1), Cbor.Arr{[u(2), u(3)]}, Cbor.Arr{[u(4), u(5)]}]}}))
    fx("dec_indef_array_25", show.t2(dh("9f0102030405060708090a0b0c0d0e0f101112131415161718181819ff")), show.t2(Some{Cbor.Arr{[u(1), u(2), u(3), u(4), u(5), u(6), u(7), u(8), u(9), u(10), u(11), u(12), u(13), u(14), u(15), u(16), u(17), u(18), u(19), u(20), u(21), u(22), u(23), u(24), u(25)]}}))
    fx("dec_indef_map", show.t2(dh("bf61610161629f0203ffff")), show.t2(Some{Cbor.Obj{[(t("a"), u(1)), (t("b"), Cbor.Arr{[u(2), u(3)]})]}}))
    fx("dec_indef_map_inner", show.t2(dh("826161bf61626163ff")), show.t2(Some{Cbor.Arr{[t("a"), Cbor.Obj{[(t("b"), t("c"))]}]}}))
    fx("dec_indef_map_fun", show.t2(dh("bf6346756ef563416d7421ff")), show.t2(Some{Cbor.Obj{[(t("Fun"), Cbor.Sim{Cbor.STrue{}}), (t("Amt"), ng(1))]}}))
    fx("dec_indef_map_empty", show.t2(dh("bfff")), show.t2(Some{Cbor.Obj{[]}}))
    fx("dec_indef_tagged", show.t2(dh("c29f5f4101ff9fffff")), show.t2(Some{tg(2, Cbor.Arr{[bs("01"), Cbor.Arr{[]}]})}))
    fx("dec_indef_deep", show.t2(dh("9f9f9f9fffffffff")), show.t2(Some{Cbor.Arr{[Cbor.Arr{[Cbor.Arr{[Cbor.Arr{[]}]}]}]}}))
    fx("dec_indef_map_indef_key", show.t2(dh("bf5f4161ff9fffff")), show.t2(Some{Cbor.Obj{[(bs("61"), Cbor.Arr{[]})]}}))
    # Well-formed heads longer than the shortest still decode.
    fx("dec_u23_long", show.t2(dh("1817")), show.t2(Some{u(23)}))
    fx("dec_u0_wide", show.t2(dh("1b0000000000000000")), show.t2(Some{u(0)}))
    fx("dec_len_long", show.t2(dh("580161")), show.t2(Some{bs("61")}))
    fx("dec_simple19", show.t2(dh("f3")), show.t2(Some{Cbor.Sim{Cbor.Other{19}}}))
    fx("dec_array_long", show.t2(dh("9a0000000101")), show.t2(Some{Cbor.Arr{[u(1)]}}))
    # Malformed input (RFC 8949 §3, Appendix F) and invalid UTF-8 text decode to None.
    fx("dec_empty", show.t2(dh("")), show.t2(None{}))
    fx("dec_trailing", show.t2(dh("0000")), show.t2(None{}))
    fx("dec_trailing_array", show.t2(dh("8000")), show.t2(None{}))
    fx("dec_truncated", show.t2(dh("18")), show.t2(None{}))
    fx("dec_truncated16", show.t2(dh("1901")), show.t2(None{}))
    fx("dec_truncated32", show.t2(dh("1a000000")), show.t2(None{}))
    fx("dec_truncated64", show.t2(dh("1b00000000000000")), show.t2(None{}))
    fx("dec_truncated_half", show.t2(dh("f93c")), show.t2(None{}))
    fx("dec_truncated_double", show.t2(dh("fb3ff00000000000")), show.t2(None{}))
    fx("dec_truncated_bytes", show.t2(dh("41")), show.t2(None{}))
    fx("dec_truncated_text", show.t2(dh("6261")), show.t2(None{}))
    fx("dec_truncated_array", show.t2(dh("81")), show.t2(None{}))
    fx("dec_truncated_map", show.t2(dh("a101")), show.t2(None{}))

def run.part3() -> IO(Unit):
  do IO<Unit>:
    fx("dec_truncated_tag", show.t2(dh("c0")), show.t2(None{}))
    fx("dec_unclosed_array", show.t2(dh("9f01")), show.t2(None{}))
    fx("dec_unclosed_map", show.t2(dh("bf0102")), show.t2(None{}))
    fx("dec_unclosed_bytes", show.t2(dh("5f4101")), show.t2(None{}))
    fx("dec_odd_indef_map", show.t2(dh("bf01ff")), show.t2(None{}))
    fx("dec_break_top", show.t2(dh("ff")), show.t2(None{}))
    fx("dec_break_definite_array", show.t2(dh("81ff")), show.t2(None{}))
    fx("dec_break_definite_map", show.t2(dh("a1ff")), show.t2(None{}))
    fx("dec_break_map_value", show.t2(dh("a101ff")), show.t2(None{}))
    fx("dec_break_tag", show.t2(dh("c0ff")), show.t2(None{}))
    fx("dec_chunk_not_string", show.t2(dh("5f00ff")), show.t2(None{}))
    fx("dec_chunk_indefinite", show.t2(dh("5f5f4101ffff")), show.t2(None{}))
    fx("dec_chunk_wrong_major", show.t2(dh("5f6161ff")), show.t2(None{}))
    fx("dec_chunk_text_in_bytes", show.t2(dh("7f4161ff")), show.t2(None{}))
    fx("dec_chunk_split_utf8", show.t2(dh("7f61c361bcff")), show.t2(None{}))
    fx("dec_chunk_bad_utf8", show.t2(dh("7f61ffff")), show.t2(None{}))
    fx("dec_utf8_bad_byte", show.t2(dh("61ff")), show.t2(None{}))
    fx("dec_utf8_truncated", show.t2(dh("62c328")), show.t2(None{}))
    fx("dec_utf8_surrogate", show.t2(dh("63eda080")), show.t2(None{}))
    fx("dec_utf8_overlong", show.t2(dh("62c080")), show.t2(None{}))
    fx("dec_utf8_past_max", show.t2(dh("64f4908080")), show.t2(None{}))
    fx("dec_utf8_lone_cont", show.t2(dh("6180")), show.t2(None{}))
    fx("dec_reserved", show.t2(dh("1c")), show.t2(None{}))
    fx("dec_reserved29", show.t2(dh("1d")), show.t2(None{}))
    fx("dec_reserved30", show.t2(dh("1e")), show.t2(None{}))
    fx("dec_reserved_nint", show.t2(dh("3c")), show.t2(None{}))
    fx("dec_reserved_bytes", show.t2(dh("5c")), show.t2(None{}))
    fx("dec_reserved_text", show.t2(dh("7c")), show.t2(None{}))
    fx("dec_reserved_array", show.t2(dh("9c")), show.t2(None{}))
    fx("dec_reserved_map", show.t2(dh("bc")), show.t2(None{}))
    fx("dec_reserved_tag", show.t2(dh("dc")), show.t2(None{}))
    fx("dec_reserved_simple", show.t2(dh("fc")), show.t2(None{}))
    fx("dec_indef_uint", show.t2(dh("1f")), show.t2(None{}))
    fx("dec_indef_nint", show.t2(dh("3f")), show.t2(None{}))
    fx("dec_indef_tag", show.t2(dh("df")), show.t2(None{}))
    fx("dec_simple_reserved", show.t2(dh("f800")), show.t2(None{}))
    fx("dec_simple_reserved31", show.t2(dh("f81f")), show.t2(None{}))
    fx("dec_simple_reserved24", show.t2(dh("f818")), show.t2(None{}))
    fx("dec_count_past_u32", show.t2(dh("9bffffffffffffffff")), show.t2(None{}))
    fx("dec_count_past_input", show.t2(dh("9a0000000201")), show.t2(None{}))

def run.part4() -> IO(Unit):
  do IO<Unit>:
    fx("dec_map_count_past_input", show.t2(dh("ba0000000201")), show.t2(None{}))
    fx("dec_bytes_past_u32", show.t2(dh("5b000000010000000061")), show.t2(None{}))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    run.part1()
    run.part2()
    run.part3()
    run.part4()
    IO.print("PASS 162 fixtures")
